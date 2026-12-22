import Critical.AnnulusFreeGradientTwinShell
import Critical.TangentSlotNearGreen
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance markedDriftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay



open private twin_shell_cost from Critical.AnnulusFreeGradientTwinShell
theorem marked_drift_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/32 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w → ∀ {D : ℝ}, 0 ≤ D →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        w^2*‖p.U (u:UnitTorusL2)-q.U (u:UnitTorusL2)‖ ≤ D*‖(u:UnitTorusL2)‖) →
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*w⁻¹^2*(Real.exp (-(γ*R))+D) := by
  have ht : DiagonalTail (1/32) (1/32) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let M := (Real.exp (1+κ)+1)*C
  have hM : 0 < M := by unfold M; positivity
  refine ⟨10*M/δ+5*(C+2*M)/δ^2,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq x y R hR hx D hD hsame f
  have h₁ : 1/32*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.base y) (he.baseClose y _ hm)
  rw [show 48*(R/48*w) = R*w by ring,show min κ γ*(R/48) = min κ γ/48*R by ring,
    ← mul_assoc (Real.exp (1+κ)+1) C] at hh
  refine ((hl hw hu hπ hG p hp).twin_drift (hl hw hu hπ hG q hq) hd hh
    (he.base y) hD hsame).trans ?_
  have hb := twin_shell_cost (C:=C*w⁻¹^2) (M:=M*w⁻¹^2) hd hw
    (by positivity) (by positivity) hD (Real.exp_pos (-(min κ γ/48*R))).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  convert hb using 1 <;> unfold M <;> ring

end Critical.Shield.Alarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedDriftGreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


/-- Exponential comparison for the actual heat-weighted columns at scale t.
The prefactor tracks the local L² size of the column and is independent of
the microscopic potentials. -/
theorem drift_marked_columns (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {D : ℝ}, 0 ≤ D → ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        (Real.exp t)^2*‖s.potentialAt l w z (u:H)-s.potentialAt l w z' (u:H)‖ ≤ D*‖(u:H)‖) →
      let a := h.contact hl ht
      ‖a.G z (markedSource a y) - a.G z' (markedSource a y)‖ ≤
        C*(Real.exp t)⁻¹^2*(Real.exp (-(γ*(R/Real.exp t)))+D) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.marked_drift_shell q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx D hD z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2/32 := by positivity
  let p := a.medium h.cube z rfl hy
  let p' := a.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hl ht hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      r^2*‖p.U (u:H)-p'.U (u:H)‖ ≤ D*‖(u:H)‖ := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) y,
    show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 ht' rfl h.cube p p' h₁ h₂ hρ hxy hD hh
end Room
end Gauge
end Critical.Shield.Method.Vary


