import assert from "node:assert/strict";
import {gzipSync} from "node:zlib";
import {inventory,sha} from "./cases.ts";
import {compiled, describe, restrictions, openJournal, checkReceipt, compare, options, sameSubject, unique} from "./references.ts";

const target = {row:1, entry:"spock/specs/sample.spock", model:"sample"};
const scope = {...target, deadlock:true, files:[{path:"sample.spock",hash:"a"},{path:"other.spock",hash:"b"}],
    duties:["invariants[0]:State::valid"], filters:["constraints[0]:State::small"], omitted:[],
    settings:["init","next","constraints","invariants"], fairness:0, modifiers:{constraints:"[1]"}, ir:"c", graph:"d"};
const build = {commit:"current",tree:"tree",binary:"current",exporter:"export",version:"one",memory:"2560M"};
const result = {version:1, model:target.model, spec:"specs/sample.spock", distinct:2,
    passed:true, unchecked:[], trace:[], outcome:{kind:"ok"}};
const call = {args:options(target), limits:{states:5000000,seconds:600}, exit:0, ms:1,
    problem:"", stderr:"",stdout:JSON.stringify(result)};
const receipt = {scope,build,call};
const check = (r:Parameters<typeof checkReceipt>[0]) => checkReceipt(r,scope,build);
const d = check(receipt);
assert.equal(d.verdict,"safe");
const bad = {...result,passed:false,trace:[{state:{n:1}}],outcome:{kind:"invariant",name:"State::valid"}};
const failed = {...call,stdout:JSON.stringify(bad),exit:12};
assert.equal(check({...receipt,call:failed}).failed,scope.duties[0]);
assert.throws(() => sameSubject({...scope,files:scope.files.slice(1)},scope),/changed source/);
assert.throws(() => sameSubject({...scope,files:scope.files.slice(0,1)},scope),/changed import/);
assert.throws(() => check({...receipt,call:{...call,args:call.args.filter(a=>a!=="--local")}}),/options/);
assert.throws(() => check({...receipt,call:{...call,args:call.args.filter(a=>a!=="--ignore-expect")}}),/options/);
assert.throws(() => check({...receipt,call:{...call,limits:{...call.limits,states:10}}}),/limits/);
assert.throws(() => check({...receipt,scope:{...scope,model:"other"}}),/wrong model/);
assert.throws(() => check({...receipt,scope:{...scope,deadlock:false}}),/deadlock/);
assert.throws(() => check({...receipt,scope:{...scope,duties:[]}}),/ordered duties/);
assert.throws(() => check({...receipt,build:{...build,binary:"old"}}),/engine identity/);
assert.throws(() => check({...receipt,call:{...failed,exit:0}}),/raw exit/);
assert.throws(() => check({...receipt,call:{...failed,stdout:JSON.stringify({...bad,passed:true})}}),/graded expect/);
assert.equal(check({...receipt,call:{...call,stdout:JSON.stringify({...result,unchecked:["later"]})}}).verdict,"held");
assert.equal(check({...receipt,call:{...call,problem:"timeout"}}).verdict,"held");
const partial = {...scope, omitted:["inductive[0]"]};
assert.equal(checkReceipt({...receipt,scope:partial},partial,build).verdict,"held");
const left = {...scope,...d};
compare(left,left);
assert.throws(() => compare(left,{...left,filters:[]}),/filter scope/);
assert.throws(() => compare(left,{...left,omitted:["properties"]}),/omission scope/);
assert.throws(() => compare(left,{...left,verdict:"violation"}),/CONTRADICTION verdict/);
assert.throws(() => compare(left,{...left,failed:"other"}),/CONTRADICTION failed duty/);
assert.throws(() => unique(new Map([[1,receipt]]),1,receipt),/duplicate receipt/);
const bytes = JSON.stringify(receipt);
const line = "REFERENCE main-1 " + sha(bytes) + " " + gzipSync(bytes).toString("base64");
assert.deepEqual(openJournal(line).get("main-1")?.value, receipt);
assert.throws(() => openJournal(line + "\n" + line), /duplicate receipt/);
assert.throws(() => openJournal(line.replace(sha(bytes), "changed")), /receipt checksum/);
// A spec may add fairness without a fairness key in the snapshot. Exercise
// both the declaration and the lowered value, including effective-only fields.
function planted(key: string, value: unknown, declared = true) {
    const path = "specs/internal_memory.spock";
    const setting = (text: string) => ({Set:{key:{text},value}});
    const body = [setting("init"),setting("next")];
    if (declared && key === "fairness") body.push(setting(key));
    const items = [
        {Spec:{name:{text:"behavior"}, entries:body}},
        {Model:{name:{text:"parent"},base:null,entries:[
            {Spec:{spec:{segments:[{text:"behavior"}]}}},setting("invariants"),
            ...(key && declared && key !== "fairness" ? [setting(key)] : [])]}},
        {Model:{name:{text:"sample"},base:{text:"parent"},entries:[]}},
    ];
    const model = {name:"sample", deadlock:true, assumptions:[], invariants:[0], step_properties:[],
        constraints:[], step_constraints:[], fairness:[], view:null, symmetry:[], ...(key ? {[key]:value} : {})};
    const ir = {model, fns:[{name:"State::valid"},{name:"State::project"},{name:"State::other"}]};
    const dump = {entry:path, lowered:{sample:null}, files:[{path,ast:{items}}],
        inventory:[{model:"sample",invariant:["State::valid"],step_property:[],temporal:[],
            refinement:[],fairness:model.fairness.length}]};
    return {...describe({...target,entry:"spock/"+path},JSON.stringify(dump),JSON.stringify(ir)),...d};
}
const plain = planted("",null);
const settings = [
    {key:"view",value:1}, {key:"symmetry",value:[0]}, {key:"terminal",value:2},
    {key:"covers",value:[{name:"goal",pred:1,carrier:[]}]},
    {key:"fairness",value:[{strong:false,action:0,binders:[],args:[]}]},
];
assert.deepEqual(restrictions(plain),[]);
for (const {key,value} of settings) {
    for (const reduced of [planted(key,value),planted(key,value,false)]) {
        compare(reduced,reduced);
        assert.deepEqual(restrictions(reduced),[key]);
        const reason = new RegExp("not comparable: " + key);
        assert.throws(() => compare(reduced,plain),reason);
        assert.throws(() => compare(plain,reduced),reason);
    }
    console.log("PASS reject plain against",key);
}
assert.throws(() => compare(planted("view",1),planted("view",2)), /not comparable: view/);
assert.throws(() => compare(planted("fairness",[{strong:true}]),planted("fairness",[{strong:false}])), /fairness/);
assert.throws(() => compare(planted("covers",[]),plain),/covers/);
assert.throws(() => compare(plain,{...plain,modifiers:undefined}),/missing effective settings/);
assert.throws(() => check({...receipt,call:{...call,stdout:call.stdout.replace('{"version"', '{"passed":true,"version"')}}), /duplicate report field/);

// Recompute checksums and seals for every mutation so that the importer
// must reject the content of the record, not a broken transport.
const units = inventory(), hash = sha(JSON.stringify(units));
function shards(verdict: string, marker: string) {
    let planted = false;
    return Array.from({length:16},(_,index) => {
        const header = {version:4,inventory:hash,index,count:16,commit:"a".repeat(40),
            caller:"b".repeat(64),checker:"c".repeat(64),
            limits:{states:10000,steps:10000,bytes:67108864,ms:30000}};
        const rows = units.filter((_,i) => i%16 === index).flatMap(u => u.requests.map((r,i) => {
            const change = u.suite === "corpus" && !planted;
            if (change) planted = true;
            const data = [u.suite,u.id,i+1,r.entry,r.model,r.expected,r.basis,
                change ? verdict : "refusal","other",JSON.stringify("refused"),15,"-",1,
                change ? marker : "-","-","-"].join("\t");
            return data + "\t" + sha(data);
        }));
        const columns = "suite id side entry model expected basis verdict category reason_json exit states ms comparison scope request_bytes checksum".replaceAll(" ","\t");
        const data = Buffer.from(["# " + JSON.stringify(header),columns,...rows,""].join("\n"));
        return "ARTIFACT full shard-" + index + ".tsv " + sha(data) + " " + data.toString("base64");
    }).join("\n");
}
const valid = shards("refusal","-");
const mixed = valid.slice(0,200) + "complete with 1 tool errors\nerror: recipe failed\n" + valid.slice(200);
assert.deepEqual(compiled(mixed),compiled(valid));
assert.throws(() => compiled(mixed.slice(0,160)+"A"+mixed.slice(162)),/shard seal/);
assert.throws(() => compiled(shards("wrong answer","-")),/CONTRADICTION/);
assert.throws(() => compiled(shards("refusal","CONTRADICTION")),/CONTRADICTION/);
assert.throws(() => compiled(shards("changed input","-")),/changed input/);
assert.throws(() => compiled(shards("unexpected","-")),/unknown compiled verdict/);
assert.throws(() => compiled(shards("refusal","match")),/comparison marker/);
console.log("PASS sealed importer, exact stderr recovery, contradiction, identity, scope and grading controls");
