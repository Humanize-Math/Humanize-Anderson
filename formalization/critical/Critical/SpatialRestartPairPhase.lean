import Critical.SpatialRestartPairSpec
import Critical.TangentFourthShape



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairPhaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderPairPhaseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

open TwoLoop.Return.Difference.Fourth (character cost cost_le)

private theorem plane_unit (d : I) (x : UnitTorus) : ‖torusOperatorModeFn 1 d x‖ = 1 := by
  simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]

private theorem balance (x : UnitTorus) (h : i+l=j+a') :
    phase i j (x,x) * phase l a' (x,x) = 1 := by
  have he : χ i x * χ l x = χ j x * χ a' x := by
    rw [← compactTorusCharacter_add_modes,← compactTorusCharacter_add_modes,h]
  have hw : conj (torusOperatorModeFn 1 i x * torusOperatorModeFn 1 l x) =
      conj (torusOperatorModeFn 1 j x * torusOperatorModeFn 1 a' x) := by
    rw [map_mul,map_mul,← character,← character,← character,← character];exact he
  let z := torusOperatorModeFn 1 j x * torusOperatorModeFn 1 a' x
  have hz : ‖z‖ = 1 := by simp [z,norm_mul,plane_unit]
  calc
    _ = z * conj (torusOperatorModeFn 1 i x * torusOperatorModeFn 1 l x) := by
      simp only [phase,z,map_mul]
      ring
    _ = z * conj z := by rw [hw]
    _ = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

private theorem pair_telescoping {x y u v : ℂ} (hx : ‖x‖=1) (hv : ‖v‖=1) :
    ‖x*y-u*v‖ ≤ ‖x-u‖ + ‖y-v‖ := by
  calc
    _ = ‖(x-u)*v + x*(y-v)‖ := by congr 1;ring
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul,norm_mul,hx,hv,mul_one,one_mul])

private theorem plane_move (hk : frequency i ≤ frequency k) (x y : UnitTorus) :
    ‖torusOperatorModeFn 1 i y - torusOperatorModeFn 1 i x‖ ≤
      4*Real.sqrt (frequency k)*dist x y := by
  rw [← dist_eq_norm,dist_comm]
  exact ((lipschitzWith_torusOperatorModeFn i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right ((cost_le i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) (by norm_num))) dist_nonneg)

private theorem plane_shift (x : UnitTorus) (p : Ends) (hi : frequency i ≤ frequency k)
    (hj : frequency j ≤ frequency k) :
    ‖phase i j p - phase i j (x,x)‖ ≤ 4*Real.sqrt (frequency k)*legs x p := by
  refine (pair_telescoping (x:=conj (torusOperatorModeFn 1 i p.1))
    (by rw [Complex.norm_conj,plane_unit]) (plane_unit j x)).trans ?_
  rw [← map_sub,Complex.norm_conj,legs,mul_add]
  exact add_le_add (plane_move hi _ _) (plane_move hj _ _)

theorem pair_phase (p q : Ends) (h : i+l=j+a') (hi : frequency i ≤ frequency k)
    (hj : frequency j ≤ frequency k) (hl : frequency l ≤ frequency k)
    (ha : frequency a' ≤ frequency k) :
    ‖phase i j p * phase l a' q - 1‖ ≤ 4*Real.sqrt (frequency k)*span₂ p q := by
  rw [← balance p.1 h]
  refine (pair_telescoping (phase_norm i j p) (phase_norm l a' (p.1,p.1))).trans ?_
  simpa only [span₂,legs,dist_self,zero_add,mul_add] using
    add_le_add (plane_shift p.1 p hi hj) (plane_shift p.1 q hl ha)

end Warm
end Critical.Tangent.Cubic

