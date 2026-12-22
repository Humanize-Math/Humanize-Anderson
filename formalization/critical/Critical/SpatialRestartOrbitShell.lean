import Critical.SpatialRestartOrbitFrost
import Critical.TangentSlotNearRitz
import Critical.TangentThermalDecay
import Critical.AlarmWaves
import Critical.AlarmDiagonalTail
import Critical.TangentSlotNearLens
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance orbitFrostShellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


/-- Local comparison for the normalized heat test, with no factor
depending on the microscopic norm of either potential. -/
theorem frost_twin_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/512 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {b : ℝ}, 0 < b → w^2 ≤ 2*b → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        p.U (u:UnitTorusL2) = q.U (u:UnitTorusL2)) →
      let f := ((b⁻¹:ℝ):ℂ) • physicalHeatVector ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/512) (1/512) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  refine ⟨4*(Real.exp (1+κ)+1)*(2*C)/δ,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq b hb hb' x y R hR hx hsame f
  have h₁ : 1/512*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2/w^2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ hb,mul_comm b]
    exact hb'
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.heat y) (he.short y _ hm)
  have hx' : ‖Decay.weight (shell x w κ (48*(R/48*w))) f‖ ≤
      (Real.exp (1+κ)+1)*(2*C*w⁻¹^4)*Real.exp (-(min κ γ*(R/48))) := by
    unfold f
    rw [map_smul,norm_smul]
    exact (mul_le_mul hb₀ hh (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  rw [show 48*(R/48*w) = R*w by ring] at hx'
  refine ((hl hw hu hπ hG p hp).twin (hl hw hu hπ hG q hq) hd hx' hsame).trans_eq ?_
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  field_simp
  ring

end Critical.Shield.Alarm

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotFrostBound : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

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


def FrostLeg (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) (A D γ : ℝ) :=
  let v := a.G z (frostPulse a x)
  ‖v‖ ≤ D/a.S ∧ ∃ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) x) ∧
    ‖v - (u:H)‖ ≤ D/a.S * Real.exp (-(γ*A^2))

theorem frost_legs (q : Plan β) :
    ∃ D γ : ℝ, 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ (z : ℕ → Ω) (x : UnitTorus),
        FrostLeg (h.contact hj ht) z x A D γ := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.frost_shell q.beta hc
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs z x
  let a := h.contact hj ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz : ‖a.G z (frostPulse a x)‖ ≤ C*r⁻¹^2 ∧
      ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (frostPulse a x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(δ*A^2)) := by
    have hz' := (hf hr hs.1 hs.2 (show 0 < a.S/512 by have := a.positive; positivity) (by rw [hy]) h.cube p h₂ a.base_pos
      (hy.symm.trans_le hb') x).2
    exact ⟨hz'.1,hz'.2 (A^2) (sq_nonneg _)⟩
  have he : C*r⁻¹^2 = C/a.S := by rw [hy,div_eq_mul_inv,inv_pow]
  rw [he,← Real.sqrt_sq hr.le,← hy] at hz
  exact hz

end Room
end Gauge
end Critical.Shield.Method.Vary

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotFrostColumnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem frost_twin_columns (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      let a := h.contact hl ht
      ‖a.G z (frostPulse a y) - a.G z' (frostPulse a y)‖ ≤
        C*(Real.exp t)⁻¹^2*Real.exp (-(γ*(R/Real.exp t))) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.frost_twin_shell q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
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
      p.U (u:H) = p'.U (u:H) := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 (show 0 < a.S/512 by have := a.positive; positivity) (by rw [hy]) h.cube p p' h₁ h₂
    a.base_pos (hy.symm.trans_le hb') hρ hxy hh
end Room
end Gauge
end Critical.Shield.Method.Vary
