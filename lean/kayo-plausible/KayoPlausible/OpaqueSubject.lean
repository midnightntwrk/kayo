module

public section
namespace KayoPlausible.OpaqueSubject

def absorb (acc x : UInt8) : Option UInt8 :=
  if acc == 7 then none else some (acc ^^^ x)

end KayoPlausible.OpaqueSubject
