import FixedMass.KernelVarianceIntegral
import PAM4D.UVDependentDiagramIntegration
import Critical.TangentFlowSpaceWire


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceShareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceShareProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent.Even

def wireCost : ℝ := 1 + Cluster.cost (Fin 2) + Cluster.cost (Fin 3) + Cluster.cost (Fin 4)

theorem wireCost_large : 1 ≤ wireCost :=
  le_trans (le_add_of_nonneg_right (Cluster.cost_nonneg (Fin 2))) <|
    le_trans (le_add_of_nonneg_right (Cluster.cost_nonneg (Fin 3)))
      (le_add_of_nonneg_right (Cluster.cost_nonneg (Fin 4)))

def target (s r d : ℝ) := Real.exp (-(2/r*(d/Real.sqrt s))) + s^20
def share (s r R : ℝ) := target s r (400*R) / wireCost

theorem target_pos (s r d : ℝ) : 0 < target s r d := by unfold target; positivity

theorem share_pos (s r R : ℝ) : 0 < share s r R :=
  div_pos (target_pos _ _ _) (zero_lt_one.trans_le wireCost_large)

theorem share_mul (s r d : ℝ) (h : C ≤ wireCost) :
    C * share s r (d/400) ≤ target s r d := by
  rw [share,show 400*(d/400) = d by ring,mul_comm,div_mul_eq_mul_div]
  exact (div_le_iff₀ (zero_lt_one.trans_le wireCost_large)).mpr
    (mul_le_mul_of_nonneg_left h (target_pos _ _ _).le)

/-- A distant bound with fixed exponent 2/r. -/
def Distant (s r d A : ℝ) (u : ℂ) : Prop :=
  r*Real.sqrt s ≤ d → ‖u‖ ≤ A*target s r d

theorem Distant.far (h : Distant s r d A u) (hr : 1 ≤ r) : Far s r d A u := by
  have he : 2/r*r = 2 := div_mul_cancel₀ _ (zero_lt_one.trans_le hr).ne'
  intro hd
  refine ⟨A,2/r,?_,he.ge,?_⟩
  · rw [he,sub_self,Real.exp_zero,mul_one]
  simpa only [target,mul_add] using h hd

theorem Distant.mono (h : Distant s r d A u) (h' : A ≤ B) :
    Distant s r d B u :=
  fun hd => (h hd).trans (mul_le_mul_of_nonneg_right h' (target_pos _ _ _).le)

theorem Distant.add {v : ℂ} (h : Distant s r d A u) (k : Distant s r d B v) :
    Distant s r d (A+B) (u+v) := by
  intro hd
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h hd) (k hd))

def LocalEntry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (s r A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ Y : (ℕ → Ω) → ℂ, X =ᵐ[ν₀] (fun z => (A:ℂ)*Y z) ∧
    Wire W Y p (r*Real.sqrt s/400) (share s r)

namespace LocalEntry
variable {X : (ℕ → Ω) → ℂ} {p : Ends}

theorem cap (h : LocalEntry W X p s r A) : Capped ν₀ 4 X A := by
  obtain ⟨ha,Y,he,hw⟩ := h
  have hb : Bound ν₀ 4 Y 1 :=
    ⟨zero_le_one,hw.meas.aestronglyMeasurable,by simpa using hw.bound⟩
  rw [← mul_one A]
  refine hb.capped.weighted ha ?_
  filter_upwards [he] with z hz
  rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]

theorem mean (h : LocalEntry W X p s r A) :
    Distant s r (dist p.1 p.2) A (avg ν₀ X) := by
  obtain ⟨ha,Y,he,hw⟩ := h
  intro hd
  let R := dist p.1 p.2/400
  have ht := hw.long R (div_le_div_of_nonneg_right hd (by norm_num)) (by
    unfold R
    linarith only [dist_nonneg (x:=p.1) (y:=p.2)])
  have hb : Bound ν₀ 4 Y (share s r R) :=
    ⟨(share_pos _ _ _).le,hw.meas.aestronglyMeasurable,by simpa using ht⟩
  rw [avg,integral_congr_ae he,integral_const_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left ((hb.mean (by decide)).trans
    (by simpa only [one_mul] using share_mul s r (dist p.1 p.2) wireCost_large)) ha

end LocalEntry

end Warm

end Critical.Tangent.Cubic
