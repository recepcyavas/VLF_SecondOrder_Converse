module

public import VLFProof.BEC

public section
namespace VLF.BEC

scoped instance erasedMeasurableSpace : MeasurableSpace Erased := ⊤
scoped instance erasedMeasurableSingletonClass : MeasurableSingletonClass Erased := ⟨fun _ => trivial⟩

end VLF.BEC
