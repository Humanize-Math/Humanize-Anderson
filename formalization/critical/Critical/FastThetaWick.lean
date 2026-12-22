import Critical.FastThetaEdgeRate
import Critical.FastThetaOuter

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaWickOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

/-- The subtracted atom is the compensating constant-mode contribution.
Its derivative is retained even though the zero eigenvalue has no angular part. -/
def wire (J : Token) (t : ℝ) (k : I) := 8*interior J t k + 4*exterior J t k +
  (if k = 0 then -(8*target J) else 0)

def wireCost (J : Token) := 40*cost J + 8*|target J|

variable (J : Token)

theorem wireCost_nonneg : 0 ≤ wireCost J := by
  have := cost_nonneg J
  unfold wireCost
  positivity

theorem atom_sum :
    HasSum (fun k : I => if k = 0 then -(8*target J) else 0) (-(8*target J)) := by
  simpa only [if_pos] using hasSum_ite_eq (0 : I) (-(8*target J))

theorem wire_block (hs : 0 < s) (ht : 0 < t) : Block s t (wire J) := by
  have hh : Block s t (fun _ k => if k = 0 then -(8*target J) else 0) :=
    ⟨fun _ => continuous_const,_,(atom_sum J).summable.norm,fun _ _ _ => le_rfl⟩
  exact (((interior_block J hs ht).times 8).plus ((exterior_block J hs ht).times 4)).plus hh

theorem wire_rate (ht : 0 < t) (hu : t ≤ 1/8) :
    |(∑' k, wire J t k)-8*target J| ≤ wireCost J*Real.sqrt t := by
  have hi := ((interior_block J ht ht).has (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)).hasSum
  have he := ((exterior_block J ht ht).has (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)).hasSum
  have hh : HasSum (wire J t)
      (8*(∑' k, interior J t k)+4*(∑' k, exterior J t k)+ -(8*target J)) :=
    ((hi.mul_left 8).add (he.mul_left 4)).add (atom_sum J)
  rw [hh.tsum_eq,wireCost,abs_le]
  constructor <;> linarith only [abs_le.mp (interior_rate J ht hu),
    abs_le.mp (exterior_rate J ht hu)]

theorem wire_none (ht : 0 < t) (k : I) :
    wire none t k = 2*(2*t*freeHeatSymbol t (massiveFrequency 1 k)) *
      (4*cutoffGreenSymbol t (massiveFrequency 1 k) + 2*cutoffGreenSymbol t 1) +
        (if k = 0 then -(8*continuum) else 0) := by
  rw [wire,interior_none ht,exterior,term,target]
  ring

end Critical.LinearFlow.Meter.Trace
