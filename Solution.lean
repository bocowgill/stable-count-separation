module

public import MarketFirstBridge.QuantitativeStableCountSeparation

@[expose] public section

namespace StableCountRegistry

open MarketFirstBridge.StableCountSeparation

/-- A measurable detector separates the two market laws at the squared log rate. -/
theorem quantitativeStableCountSeparation : QuantitativeSeparation :=
  MarketFirstBridge.StableCountSeparation.quantitativeStableCountSeparation

/-- The normalized stable count satisfies the corresponding ordinary-market upper tail. -/
theorem quantitativeStableCountTail : QuantitativeCountTail :=
  MarketFirstBridge.StableCountSeparation.quantitativeStableCountTail

end StableCountRegistry
