import B1V1Matrix

/- Fixture parent identities computed independently of both packets.
   Inputs are the original source and graph, validated constants, fixed VM
   settings, fixture tool tag and run labels from the reservation test. -/
namespace B1.V1.Scheduled.Pins

def die : CertifiedRun.Identity :=
  ⟨"die_hard.spock","die_hard",
    "5aad91e4458c6c30914bedf134e68d48a9523f69684c72f2396d04f2ad5e40d0",
    "22c7dc5e08b8a385da672a9e946743b91006278dc82e2a6bca33b00f47d7cad7",
    "6538cac8140ca5a99eb225a1aac9dc9526860570fcf912db02e4b9f5b4cbb8d7",
    "f26a79a271e3f697bdcbd0134751c63fe69354016cca4275f82ec88d556bae72",
    "572d2adfd67c9f860d250ff00f55d4405a6ce8cae9b5abb3e6247301b7bd8968",
    "ed496ba90202e0cdb8c709129fcc845c79b7a7f27af581820b8d72a1749b9300"⟩

def meter : CertifiedRun.Identity :=
  ⟨"probe.spock","probe",
    "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    "8f2b715738214e5bffe0f8baa4fc9d0014e22cda472f4a67098f1418d3b3f437",
    "67b908381de46f7075d02edd129f7be2adfa24453259d67ec2214fdb08d09705",
    "f26a79a271e3f697bdcbd0134751c63fe69354016cca4275f82ec88d556bae72",
    "572d2adfd67c9f860d250ff00f55d4405a6ce8cae9b5abb3e6247301b7bd8968",
    "2d8d693177ac44895fc02c009ec3f6af32e51eb00783c17000d7051d1662b93a"⟩

def rotor : CertifiedRun.Identity :=
  ⟨"orbit.spock","orbit",
    "f9f4e44b2a1de4ec1f0ae99bfbbe955bb02d21dc94e4197feb6902a13432b196",
    "ba24f1d8c72fad552e447c5322add3bf0b45d969d3b38c23b2399f847dc70878",
    "aea07c23bf2c2d9d1ad8cd49b06d7b8e1ebc7cc9b359e3154007ede77d99acb6",
    "f26a79a271e3f697bdcbd0134751c63fe69354016cca4275f82ec88d556bae72",
    "572d2adfd67c9f860d250ff00f55d4405a6ce8cae9b5abb3e6247301b7bd8968",
    "c9ed02ae50868f5e80d81ebc006faef8b2b2101f85c7e1805be657907858ca8a"⟩

elab "matrixRead% " dir:str : term => do
  let expected ← match dir.getString with
    | "die_hard" => pure die
    | "front" => pure meter
    | "orbit" => pure rotor
    | _ => throwError "no parent identity for this fixture"
  quoteWrapper expected (IO.FS.readFile s!"captures/{dir.getString}/matrix-packet.json")

end B1.V1.Scheduled.Pins
