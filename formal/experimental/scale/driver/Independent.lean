import SourceJoin

namespace F0029.Indexed.Sample

theorem independent : SourceSem.checkSafe packet.graph packet.id.model states = true :=
  SourceIndex.finish sourceExact sourceStarts sourceAll

#print axioms independent
end F0029.Indexed.Sample
