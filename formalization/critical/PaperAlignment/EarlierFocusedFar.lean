import PaperAlignment.EarlierFocusedDistant
import PaperAlignment.EarlierFocusedClean
import PaperAlignment.EarlierFocusedObservations

/-! Full-law estimates beyond linear separation, including zero tangents and both boundary readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedFarUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory

theorem jump_safe (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) (hc : RestartCover W φ m B K)
    (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A}
      {x : State} (d : Board s (-A,x,0) N θ M),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {y : ℝ} (_e : s.Shot y),
      (ν₀).real (d.room.self_of_nhds.safe (s.grid.firstFace y))ᶜ ≤
        Real.exp (-256*((historyExponent m+K₀+60)*A)) := by
  obtain ⟨T,ht⟩ := hc.1
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht'.eventually (jump_full_exclusion family hh hb hδ hu hT hc.2)] with R he
  filter_upwards [ht'.eventually he] with J he
  obtain ⟨T₀,he⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop T,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop (1:ℝ)] with N h₁ h₂ h₃ h₄
  intro A θ M s x d hx hrun y e
  let h := d.room.self_of_nhds
  have hp := he A (h₁.trans d.fit.low) h (neg_neg A) hx hrun
  have hlen : h.data.i.length = A := (record_length h.pos x).trans (neg_neg A)
  have hclip := ht h.data.i ((h₂.trans d.fit.low).trans_eq hlen.symm) h.data.size.strength
  rw [hlen,show restartPrice m K+2+1 = restartPrice m K+3 by ring] at hclip
  have hs := h.safe_price le_rfl (h₃.trans d.fit.low) hclip hp
  refine (measureReal_mono (Set.compl_subset_compl.mpr
    (show h.safe s.grid.k ⊆ h.safe (s.grid.firstFace y) from fun z hz => Shot.later_safe h e.bound hz))).trans
      (hs.trans (Real.exp_le_exp.mpr ?_))
  have hh₀ : 256*(historyExponent m+K₀+60) ≤ restartPrice m K + 2 := by
    unfold restartPrice
    linarith only [frozenExponent_history m K,hK,historyExponent_nonneg m]
  linarith only [mul_le_mul_of_nonneg_right hh₀ s.pos.le,s.pos]

def JumpFar (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k : ℕ)
    (H K₀ E δ γ : ℝ) :=
  ∀ {l : ℕ}, l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ u : ℝ, E*A ≤ u →
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V
        (Real.exp (-δ*u)*d.paperMajor X H k + Real.exp (-(K₀+2)*A)*H)) ∧
      ∀ U : ℝ, u*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z)
          (2*(Real.exp (-γ*u)*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H)

theorem jump_far_rows (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧
    ∀ M : ℝ, ∃ E : ℝ, 16 ≤ E ∧
    ∀ᶠ N in atTop, ∀ {A θ C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
      d.JumpFar e X k H K₀ E δ γ := by
  obtain ⟨δ,hδ₁,D₁,hD₁,h₁⟩ := jump_linear_distance W φ m B family (by decide : 0 < 64)
  obtain ⟨γ,hγ,h₂⟩ := earlier_linear_locality W φ m B family (by decide : 0 < 64)
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [jump_safe family hh hb hδ hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  refine ⟨δ,γ,hδ₁,hγ,?_⟩
  intro M
  obtain ⟨D₂,hD₂,h₂⟩ := h₂ |M|
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hs,h₁,h₂,jump_global_moments W φ m B hh,eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hs h₁ h₂ hg hN hlog
  intro A θ C x s d hr hx hrun k hk y hl hu e X H hX l hl₁ hl₂ p V u hu₀
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hA : 1 ≤ A := by linarith only [hN.trans d.fit.low]
  have hH := (norm_nonneg _).trans hX
  have hmajor := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  by_cases hzero : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = 0
  · have hb := hg d hw hv X (H:=0) (by
      change ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ 0
      rw [hzero,norm_zero]) hl₂ e p
    rw [mul_zero] at hb
    have hb' : Bound ν₀ 128 V 0 := hb.limit (by decide)
    constructor
    · intro _
      exact hb'.mono (by positivity)
    intro U _
    exact (Twin.jump_cond_cost (rawInfo W (testing U p.1)).le hb').mono (by rw [mul_zero]; positivity)
  have hX' := hX.trans (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) s.pos.le)))
  have hscale : scaling (-A,x,0) A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H :=
    (balancing_norm (w:=(-A,x,0)) s.pos.le hzero).trans hX'
  have hj := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hy := Real.exp_le_exp.mp
    ((d.origin_radius_lower hlog).trans ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl))
  have hr' (i : ℕ) (hi : i < l) : Tangent.Radii.radius N A θ i ≤ Real.exp y :=
    (d.fit.site_le hr (by omega : i ≤ k) hk.le).trans hl
  have h₃ := (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) s.pos.le).trans hu₀
  have h₄ := (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) s.pos.le).trans hu₀
  have h₅ := hs d hx hrun e
  have h₆ := hg d hw hv X hX hl₂ e p
  have h₇ := d.room.self_of_nhds.safe_meas e.bound
  constructor
  · intro hsep
    refine (Twin.jump_transfer (a:=0) (rawInfo W (testing 0 p.1)).le hA hH h₇ h₅ h₆).1 ?_
    exact h₁ d hw hv X hX' hscale hl₂ hj e.arc p u h₃ hsep k hk.le
  intro U hU
  refine (Twin.jump_transfer (r:=0) (rawInfo W (testing U p.1)).le hA hH h₇ h₅ h₆).2 ?_
  obtain ⟨Y,hY,hY'⟩ := h₂ d le_rfl hr hplate hv X hX' hscale hl₂ hj e.arc hy hr' p u h₄ k hk.le
  exact ⟨_,hY.mono (rawInfo_mono (Metric.closedBall_subset_closedBall hU)) le_rfl,hY' _ (by decide)⟩

#print axioms jump_far_rows

end Board
end Gauge
end Critical.Shield.Method.Vary