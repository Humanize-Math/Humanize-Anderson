import PaperAlignment.EarlierFocusedLimits
import PaperAlignment.EarlierFocusedClosed
import PaperAlignment.EarlierFocusedRitz

/-! A common normalized L¹²⁸ payment for every candidate boundary at both endpoints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedUniformUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}

variable {hk : k < endIndex} {ν P₀ : ℝ}

theorem FocusPaid.mono {hi : i ≤ endIndex} {X : TangentV} (hE : 0 ≤ E)
    (h : d.FocusPaid y hi X x b z z' U δ₀ δ ξ E a g Z₁)
    (hw : Z₁ ≤ Z₂) : d.FocusPaid y hi X x b z z' U δ₀ δ ξ E a g Z₂ := by
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hs := div_le_div_of_nonneg_right hw (by positivity :
    0 ≤ scaling w A (r₀) X*(Real.exp y)^2)
  refine ⟨h.1.trans hs,?_,h.2.2.trans hs⟩
  intro v hv
  obtain ⟨h₀',h₁⟩ := h.2.1 v hv
  exact ⟨h₀'.trans hs,fun j hj => ⟨(h₁ j hj).1.trans hs,
    (h₁ j hj).2.trans (mul_le_mul_of_nonneg_right hs hE)⟩⟩

def FocusUniform (d : Board s w N θ M) (y : ℝ) (hk : k < endIndex)
    (X : TangentV) (ν : ℝ) (n : ℕ) (x b : UnitTorus) (U δ₀ δ ξ E : ℝ) (a g : EarlierDrift) (Z : ℝ) :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U b)).restrict (S ×ˢ S)
  ∃ V : ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Bound μ 128 V Z ∧
    ∀ᵐ z ∂μ, ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
      d.FocusPaid y hi X x b z.1 z.2 U δ₀ δ ξ E a g (V z)

theorem earlier_focus_uniform {hk : k < endIndex} {X : TangentV} (he : 0 ≤ E)
    (h : ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
      d.CoupledCosts y hi X x b U δ₀ δ ξ E a g P₀) :
    d.FocusUniform y hk X ν n x b U δ₀ δ ξ E a g (((2*(2*n)+1:ℕ):ℝ)*P₀) := by
  let I := Fin (2*(2*n)+1)
  simp only [CoupledCosts] at h
  choose T hT ht using h
  have hh := Bound.uniform_sum (T:=fun j z => ‖T j z‖) (by decide)
    Finset.univ (fun j _ => (hT j).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [ae_all_iff.mpr ht] with z hz j
  refine (hz j).mono he ?_
  exact ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans
    (Finset.single_le_sum (f:=fun i => ‖T i z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))

def focusedCoverPrice (a g : EarlierDrift) (A : ℝ) (n f : ℕ) (H D K₂ σ : ℝ) :=
  ((2*(2*n)+1:ℕ):ℝ)*(3*(2*(focusSideBill a A f H K₂ σ+focusSideBill g A f H K₂ σ+
    Real.exp (-2*A)*D+Real.exp A*(Real.exp (-2*A)*D))+focusVariation g A f*(2*H)))

theorem earlier_focus_cover (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M K₂ θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedCoverPrice a g A n f (d.paperMajor X H k) H K₂
            (scaling w A (Tangent.Radii.radius N A θ 0) X)) := by
  intro f
  let ξ₀ := Room.focusedExponent m
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Room.RawMotion.window_response W φ m B).and
    ((focus_tail_rates q ξ₀ hδ₀).and (focus_tail_rates q ξ₀ (half_pos hδ))))
  filter_upwards [earlier_focus_limits W φ m family B M K₂ θ Z n a hZ,
    earlier_focus_limits W φ m family B M K₂ θ Z n g hZ,
    reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*q.setup.loss.K),
    eventually_ge_atTop (8*((2+1)+B+1)+2)] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hne hX x b U E hU he hE
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have he' : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,h₅,hw',Real.add_one_le_exp (-w.1)]
  have hres : d.ThermalReserve 256 := h₃ d hw' hv
  have hσ := (balancing_norm (w:=w) s.pos.le hne).trans hX
  have hξ : historyExponent m + 2 + 80 ≤ ξ₀ := by
    unfold ξ₀ Room.focusedExponent
    linarith only [historyExponent_nonneg m]
  have ht : Real.exp (-(6*A)) ≤ s.startTime := by
    rw [←neg_mul]
    exact micro_bottom (by norm_num) (s.start 0).hb (h₈.trans d.fit.low)
      (by rw [record_length]; linarith only [s.pos])
  obtain ⟨ht₁,ht₂,ht₃⟩ := hT A (h₄.trans d.fit.low)
  refine earlier_focus_uniform ((Real.exp_pos _).le.trans he) ?_
  intro j i hi
  have hj : i ≤ k := candidate_le _
  have hor := (d.level_le hk.le hj hr).trans (d.shot_between hk hl hu).2.1
  have ho := ht₁ d.room.self_of_nhds d.room he' (d.motion hi X)
  have hab := h₁ d hk hr hplate hv hres hl hu hs X e t hX hσ j
  have hgb := h₂ d hk hr hplate hv hres hl hu hs X e t hX hσ j
  exact earlier_focus_coupling e t.slender.1 he hor (hab.1 x) (hgb.1 x)
    (d.earlier_focus_tail_window hi X e hr ho hres hX hσ hξ (h₆.trans d.fit.low)
      (h₇.trans d.fit.low) (ht₂ ht))
    (d.earlier_focus_tail_window hi X e hr ho hres hX hσ hξ (h₆.trans d.fit.low)
      (h₇.trans d.fit.low) (ht₃ ht))
    (hgb.2 b hU hE)

#print axioms earlier_focus_cover

def focusedPolynomial (a g : EarlierDrift) (A : ℝ) (n f : ℕ) :=
  ((2*(2*n)+1:ℕ):ℝ) * (3*(2*(focusHeight a A f + focusHeight g A f + 4)
      + 2*focusVariation g A f))

theorem focused_price_polynomial {Q D K₂ σ : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hs : σ ≤ D) (hK : 2 ≤ K₂) (hQ : Real.exp (-A)*D ≤ Q) :
    focusedCoverPrice a g A n f Q D K₂ σ ≤ focusedPolynomial a g A n f * Q := by
  have hp : Real.exp A * (σ*Real.exp (-K₂*A)) ≤ Q := by
    refine le_trans ?_ hQ
    rw [mul_left_comm,←Real.exp_add,mul_comm (Real.exp (-A))]
    exact mul_le_mul hs (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hK hA])) (Real.exp_pos _).le hD
  have h₁ : Real.exp (-2*A)*D ≤ Q := by
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA] :
      -2*A ≤ -A)) hD).trans hQ
  have h₂ : Real.exp A*(Real.exp (-2*A)*D) ≤ Q := by
    rw [←mul_assoc,←Real.exp_add,show A + -2*A = -A by ring]
    exact hQ
  unfold focusedCoverPrice focusedPolynomial focusSideBill
  rw [mul_assoc ((↑(2*(2*n)+1:ℕ)):ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₁,h₂,hp]

theorem FocusUniform.mono {hk : k < endIndex} {ν : ℝ} {X : TangentV}
    (h : d.FocusUniform y hk X ν n x b U δ₀ δ ξ E a g Z₁)
    (hw : Z₁ ≤ Z₂) : d.FocusUniform y hk X ν n x b U δ₀ δ ξ E a g Z₂ := by
  obtain ⟨V,hV,hv⟩ := h
  exact ⟨V,hV.mono hw,hv⟩

theorem earlier_focus_polynomial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M K₂ θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hK : 2 ≤ K₂) (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedPolynomial a g A n f * d.paperMajor X H k) := by
  intro f
  filter_upwards [earlier_focus_cover W φ m family hh B M K₂ θ Z n a g hZ hδ hδ₀,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hf hN
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hne hX x b U E hU he hE
  have hσ := (balancing_norm (w:=w) s.pos.le hne).trans hX
  have hH := (norm_nonneg _).trans hX
  exact (hf d hk hr hplate hw hx hl hu hs X e t hne hX x b hU he hE).mono
    (focused_price_polynomial s.pos.le hH hσ hK (d.floor_le_paperMajor hk.le X hH hN))

#print axioms earlier_focus_polynomial

end Board
end Gauge
end Critical.Shield.Method.Vary