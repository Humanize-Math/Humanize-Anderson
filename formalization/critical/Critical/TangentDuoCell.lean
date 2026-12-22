import Critical.TangentDuoDepth
import Critical.AnnulusFrozenCube
import Critical.AnnulusEvenSum
import Critical.AnnulusFrozenSegment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoCellSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoCellBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


local notation "η₁" => (1/100000000 : ℝ)
open Tangent.Match


/-- The extension of a row away from the safe set still has the same
operator formula. This matters because centering uses the full law. -/
theorem full_row (k : ℕ) (X : Column) (r : s.Shot y) (z : ℕ → Ω) :
    r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (head₁)) z =
      b.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) r z := by
  let v := forward (r₀) w.2.1.2.1 X
  let U := b.terminalValue k X (b.terminalWalk X k) (head₁)
  let a := h.contact r.bound r.arc
  have hc (α : ℝ) (T : UnitTorusOperator) : (α:ℂ) • T = α • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  unfold earlierMark earlierJet Room.correctedJet
  rw [hc]
  let V := h.tangentJet (head₁) z v
  change Shot.sandwich a z v.2.1 V +
      (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (U z * a.G z)) = Shot.sandwich a z v.2.1 (V-U z)
  rw [Shot.sandwich,Shot.sandwich,sub_mul,←add_sub_assoc,mul_sub,smul_sub,
    Complex.ofReal_neg,neg_smul,neg_smul,sub_neg_eq_add]

local notation "cost₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "v₀" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "mark₀" => b.earlierMark k X (v₀) (cost₀)
local notation "μ₀" => Measure.restrict (ν₀) (h.safe (head₁))
attribute [local fun_prop] continuous_physicalHeatVector

theorem terminal_cell_report (r : s.Shot y)
    (hs : b.EarlierSize k X (v₀) (cost₀) H c)
    (ha : b.observedDepth k X r ≤ L) (hL : 0 ≤ L) (x : Ends) :
    let a := h.contact r.bound r.arc
    let T := (mark₀) r
    Bound (μ₀) 128 (fun z => Reading.report a.positive (T z - ∫ b, T b ∂ν₀) x)
      (2*L + Real.sqrt ((ν₀).real (h.safe (head₁))ᶜ) *
        (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H)))) := by
  intro a T
  have hM := b.earlier_measured k X (v₀) (cost₀) r
  let g (U : Op) := Reading.report a.positive U x
  have hc : Continuous g := by unfold g Reading.report physicalHeatSmoothedKernel; fun_prop
  have he : Bound (μ₀) 128 (fun z => g (T z)) L :=
    (((b.observedDepth_iff k X r rfl hL).mp ha) x).bound (hc.comp_aestronglyMeasurable hM)
  have hu : a.S ≤ 1 := h.observation_time r.bound r.arc
  have hc' := Reading.report_bound.choose_spec.1
  have hS := a.positive
  have hβ := q.beta
  have hK := kineticCost_nn s
  let D := Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H))
  have hh : Capped ν₀ 128 (fun z => g (T z)) D := by
    obtain ⟨Y,hY,hy⟩ := hs.total r.bound
    unfold D
    rw [←mul_assoc]
    refine hY.capped.weighted (by positivity) ?_
    filter_upwards [hy] with z hz
    refine (Reading.report_bound.choose_spec.2 hS hu _ x).trans ?_
    have hb := Reading.sandwich_budget a z hu (h.bounded r.bound (restore W z))
      (v₀).2.1 (b.earlierJet k X (v₀) (cost₀) (head₁) z)
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [←mul_assoc, show Reading.report_bound.choose*a.S*(4/β^2/a.S) =
        Reading.report_bound.choose*(4/β^2) by field_simp; ring,
      mul_assoc (Reading.report_bound.choose*(4/β^2)) (kineticCost s + 1) ‖Y z‖]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self (Y z)))
      (by positivity : 0 ≤ kineticCost s+1))
    unfold kineticCost at hK ⊢
    nlinarith only [hK,norm_nonneg (Trajectory.Body.kinetic (v₀).2.1),
      mul_nonneg hK (norm_nonneg (b.earlierJet k X (v₀) (cost₀) (head₁) z))]

  have hm := hh.safe_mean (h.safe_meas r.bound) he
  have hn : ‖g (∫ b, T b ∂ν₀)‖ ≤ L +
      Real.sqrt ((ν₀).real (h.safe (head₁))ᶜ) * D := by
    by_cases hi : Integrable T ν₀
    · change ‖r.cubeEntry h (∫ b, T b ∂ν₀) x‖ ≤ _
      rw [r.cubeEntry_mean h _ hi]
      exact hm
    rw [integral_undef hi]
    simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,norm_zero]
    exact (norm_nonneg _).trans hm
  have hz := (Even.Bound.constant (μ:=ν₀) (p:=128) hn).mono_measure
    (Measure.restrict_le_self (s:=h.safe (head₁)))
  convert he.sub hz (by decide) using 1
  case h.e'_8 => unfold D; ring
  funext z
  change g (T z - _) = g (T z) - g _
  simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

theorem terminal_cube
    (hs : b.EarlierSize k X (v₀) (cost₀) H c)
    (ha : b.observedDepth k X (s.flat_shot b.grid k) ≤ L)
    (hL : 0 ≤ L) (x : UnitTorus) :
    Bound ((ν₀).restrict (h.safe ((level) k))) 128 (b.terminalReading k X x)
      ((2*(|D₀*Real.log A|+1))^4*(2*L + Real.sqrt ((ν₀).real (h.safe ((level) k))ᶜ) *
        (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H))))) := by
  let r := s.flat_shot b.grid k
  let T := (mark₀) r
  let ℓ := D₀*Real.log A
  let μ := (ν₀).restrict (h.safe ((level) k))
  let C := 2*L + Real.sqrt ((ν₀).real (h.safe ((level) k))ᶜ) *
    (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H)))
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let V := ∫ b, T b ∂ν₀
  let E := Shot.cube (b.grid.scale k) ℓ x
  let f (z : Op × Ends) := (r.cubeEntry h (z.1 - V) z.2).re
  let F (z : (ℕ → Ω) × Ends) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f Shot.cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm (ν : Measure Ends) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F (μ.prod ν) := by
    have hh := (b.earlier_measured k X (v₀) (cost₀) r).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    exact hf.comp_aestronglyMeasurable (hh.prodMk measurable_snd.aestronglyMeasurable)
  have h₀ (p : Ends) := b.terminal_cell_report r hs ha hL p
  have hz := Even.Bound.set_average (ρ:=volume) (by decide : 128 ≠ (0:ℕ)) (h₀ (x,x)).pos hm
    (fun p => (h₀ p).major (h₀ p).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) E
  have hp : 0 < b.grid.scale k := Real.exp_pos _
  have hv := hz.scale ((b.grid.scale k ^ 8)⁻¹)
  have he : ‖(b.grid.scale k ^ 8)⁻¹‖ * (volume.real E * C) ≤
      (2*(|D₀*Real.log A|+1))^4*C := by
    rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (h₀ (x,x)).pos
    rw [inv_mul_le_iff₀ (by positivity)]
    exact Shot.cube_volume hp ℓ x
  unfold terminalReading Shot.cellReading
  have hr : r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) = T :=
    funext (b.full_row k X r)
  change Bound μ 128 (fun z => r.cubeIntegral h (b.grid.scale k) ℓ
    (r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) z -
      ∫ b', r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) b' ∂ν₀) x) _
  rw [hr]
  simpa only [F,f,V,E,Shot.cubeIntegral,smul_eq_mul] using hv.mono he


include b in
theorem terminal_reading_bound {o : ℕ}
    (hs : b.EarlierSize k X (v₀) (cost₀) H (2*historyExponent m+60))
    (ha : b.observedDepth k X (s.flat_shot b.grid k) ≤ A^o * H)
    (hH : 0 ≤ H) (hD : |D₀| ≤ A) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) k))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (x : UnitTorus) :
    Bound ((ν₀).restrict (h.safe ((level) k))) 128 (b.terminalReading k X x)
      (A^(o+13)*H) := by
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have h₁ := b.grid.fit.positive.le
  refine (b.terminal_cube hs ha (by positivity) x).mono
    (le_trans ?_ (segment_price hD h₄ h₁ le_rfl hH (le_refl (A^o*H))))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have he : Real.sqrt ((ν₀).real (h.safe ((level) k))ᶜ) ≤
      Real.exp (-(2*historyExponent m + 80)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans ?_⟩
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,mul_le_mul_of_nonneg_right (crudePrice_history m) hp.le,
      mul_nonneg (historyExponent_nonneg m) hp.le]
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  have hkr := kineticCost_nn s
  have hR := Reading.report_bound.choose_spec.1
  refine (mul_le_mul he (mul_le_mul hr (mul_le_mul hk
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) hH)
      (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  simp only [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hH

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
