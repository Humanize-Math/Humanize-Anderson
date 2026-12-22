import Critical.TransitPointMix
import FixedMass.PhysicalCoarseTestPairing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {τ M E F R C : ℝ} {hτ : 0 < τ}

theorem Prefilter.mono {f : UnitTorusL2} (h : Prefilter hτ M E f)
    (hk : M ≤ R) (hf : E ≤ F) : Prefilter hτ R F f := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu.trans hk,he.trans hf⟩

theorem Prefilter.sub {f g : UnitTorusL2} (h : Prefilter hτ M E f)
    (k : Prefilter hτ R F g) : Prefilter hτ (M+R) (E+F) (f-g) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  refine ⟨u-v,(norm_sub_le _ _).trans (add_le_add hu hv),?_⟩
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add he hf)

theorem Prefilter.add {f g : UnitTorusL2} (h : Prefilter hτ M E f)
    (k : Prefilter hτ R F g) : Prefilter hτ (M+R) (E+F) (f+g) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  refine ⟨u+v,(norm_add_le _ _).trans (add_le_add hu hv),?_⟩
  rw [map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add he hf)

theorem heat_prefilter (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) (h : τ ≤ s)
    (u : UnitTorusL2) : Prefilter hτ ‖u‖ 0 (torusFourierHeat s hs.le u) := by
  refine ⟨torusFourierHeat _ (sub_nonneg.mpr h) u,
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left
      (norm_nonneg _) (torusFourierHeat_norm_le _ _)),?_⟩
  rw [torusFourierHeat_unit_add_apply]
  have he : τ + (s-τ) = s := by ring
  have hh : torusFourierHeat (L := 1) _ (add_nonneg hτ.le (sub_nonneg.mpr h)) =
      torusFourierHeat s hs.le := by congr 1
  rw [hh,sub_self,norm_zero]

theorem corr_prefilter (hτ : 0 < τ) (hs : τ ≤ a.S/16) {f : UnitTorusL2}
    (hf : ‖f‖ ≤ F) : Prefilter hτ (2/a.S*F) 0 (a.a.L a.s f) := by
  have hu := heat_prefilter hτ (warm_pos a.positive) hs (boost a.a a.positive f)
  rw [heat_boost,a.corr_eq] at hu
  exact hu.mono (((boost a.a a.positive).le_opNorm _).trans (mul_le_mul
    (boost_norm _ _) hf (norm_nonneg _) (div_nonneg (by norm_num) a.positive.le))) le_rfl

/-- Uniform heat preimages for a later bounded update. -/
def Warms (hτ : 0 < τ) (M E : ℝ) (T : UnitTorusOperator) : Prop :=
  ∀ (f : UnitTorusL2) {F : ℝ}, ‖f‖ ≤ F → Prefilter hτ (M*F) (E*F) (T f)

def columnSize (C : ℝ) := a.S/δ * C

def prepSize (M C : ℝ) :=
  C + ((M + (2/a.S + 2/b.S)) * columnSize a C)

theorem leg_of_warms (hτ : 0 < τ)
    (ha : τ < a.S/16) (hb : τ ≤ b.S/16)
    (h : Warms hτ M E (a.b.V z - b.b.V z))
    (x : UnitTorus) (hC : ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) x‖ ≤ C) :
    leg a b z hτ (prepSize a b M C) (E*columnSize a C) (columnSize a C) x := by
  let f := physicalHeatVector (L := 1) (warm_pos a.positive) x
  have hh : f = torusFourierHeat _ hτ.le (physicalHeatVector (sub_pos.mpr ha) x) := by
    rw [physicalHeatVector_add hτ (sub_pos.mpr ha)]
    unfold f
    congr 1
    ring
  have hf : Prefilter hτ C 0 f := ⟨_,hC,by rw [← hh,sub_self,norm_zero]⟩
  have hg : ‖a.G z f‖ ≤ columnSize a C := by
    have hu : ‖f‖ ≤ C := by
      rw [hh]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hC
    exact ((a.G z).le_opNorm _).trans (mul_le_mul (show ‖a.G z‖ ≤ a.S/δ from
      (a.solve z).choose_spec.2) hu (norm_nonneg _) (div_nonneg a.positive.le a.pos.le))
  refine ⟨?_,hg⟩
  change Prefilter _ _ _ (returned a b z f)
  rw [returned,increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply (a.a.L _)]
  exact (hf.sub ((h _ hg).add ((corr_prefilter a hτ ha.le hg).sub
    (corr_prefilter b hτ hb hg)))).mono (by unfold prepSize; exact le_of_eq (by ring))
      (by exact le_of_eq (by ring))

end Gauge.Shot
end Critical.Shield.Method.Vary
