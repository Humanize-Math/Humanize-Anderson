import PaperAlignment.EarlierFocusedTailWindow
import PaperAlignment.EarlierFocusedCollected

/-! Couple the two single-sample majorants and the old-boundary variation, uniformly before selecting a gap. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedLimitsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FocusPaid (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV)
    (x b : UnitTorus) (z z' : ℕ → Ω) (U δ₀ δ ξ E : ℝ) (a g : EarlierDrift) (Z : ℝ) :=
  let Z₀ := Z/(scaling w A (r₀) X*(Real.exp y)^2)
  0 ≤ Z₀ ∧
  (∀ v, v = z ∨ v = z' →
      d.focusAbsolute hi X x v (Real.exp y) a.L a.κ a.γ ≤ Z₀ ∧
      ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X v δ₀ ξ j ≤ Z₀ ∧ d.focusTail hi X v (δ/2) ξ j ≤ Z₀*E) ∧
  d.focusRelative hi X x b z z' (Real.exp y) U g.L g.κ g.γ E ≤ Z₀

def FocusSide (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) (δ₀ δ ξ : ℝ) (a g : EarlierDrift) (Z : ℝ) :=
  let Z₀ := Z/(scaling w A (r₀) X)
  0 ≤ Z ∧ d.focusFund hi X x z (Real.exp y) a ≤ Z ∧
    d.focusFund hi X x z (Real.exp y) g ≤ Z ∧
    ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
      d.focusTail hi X z δ₀ ξ j ≤ Z₀ ∧
      d.focusTail hi X z (δ/2) ξ j ≤ Z₀*Real.exp (-A)

theorem FocusPaid.of_sides {hi : i ≤ endIndex} {X : TangentV} (hr : Real.exp y ≤ 1) (he : Real.exp (-A) ≤ E)
    (h₁ : d.FocusSide y hi X x z δ₀ δ ξ a g Z₁)
    (h₂ : d.FocusSide y hi X x z' δ₀ δ ξ a g Z₂)
    (h₃ : d.focusCorrection hi X b z z' (Real.exp y) U E g ≤ Z₃) (h₄ : 0 ≤ Z₃) :
    d.FocusPaid y hi X x b z z' U δ₀ δ ξ E a g (3*(Z₁+Z₂+Z₃)) := by
  let σ := scaling w A (r₀) X
  let r := Real.exp y
  let V := 3*(Z₁+Z₂+Z₃)
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hr' : 0 < r := Real.exp_pos _
  have hn := h₁.1
  have hn' := h₂.1
  have hV : 0 ≤ V := by unfold V; positivity
  have hp : σ*r^2 ≤ σ := mul_le_of_le_one_right hσ.le (pow_le_one₀ hr'.le hr)
  refine ⟨div_nonneg hV (mul_nonneg hσ.le (sq_nonneg _)),?_,?_⟩
  · intro v hv
    obtain ⟨Y,hY,hy⟩ : ∃ Y, d.FocusSide y hi X x v δ₀ δ ξ a g Y ∧ Y ≤ V := by
      rcases hv with rfl | rfl
      · exact ⟨_,h₁,by unfold V;linarith only [hn,hn',h₄]⟩
      exact ⟨_,h₂,by unfold V;linarith only [hn,hn',h₄]⟩
    have hu : Y/σ ≤ V/(σ*r^2) := div_le_div₀ hV hy (by positivity) hp
    refine ⟨(le_div_iff₀' (by positivity : 0 < σ*r^2)).mpr
      ((focus_absolute_funded a hr').trans (hY.2.1.trans hy)),?_⟩
    intro j hj
    have hh := hY.2.2.2 j hj
    exact ⟨hh.1.trans hu,hh.2.trans (mul_le_mul hu he (Real.exp_pos _).le
      (div_nonneg hV (by positivity)))⟩
  exact (le_div_iff₀' (by positivity : 0 < σ*r^2)).mpr ((focus_relative_funded g hr' he).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁.2.2.1 h₂.2.2.1) h₃) (by norm_num)))

def SideFund (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (g : EarlierDrift) (Z : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y Z ∧
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind i) → d.focusFund hi X x z (Real.exp y) g ≤ Y z

def SideTail (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV)
    (δ ξ Z : ℝ) :=
  ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U Z ∧
    ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
      d.focusTail hi X z δ ξ j ≤ U z/scaling w A (r₀) X)

theorem earlier_focus_sides {hi : i ≤ endIndex} {X : TangentV} (hl : (ind i) ≤ s.grid.firstFace y)
    (h₁ : d.SideFund y hi X x a Z₁) (h₂ : d.SideFund y hi X x g Z₂)
    (h₃ : d.SideTail y hi X δ₀ ξ Z₃) (h₄ : d.SideTail y hi X (δ/2) ξ Z₄) :
    ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V (Z₁+Z₂+Z₃+Real.exp A*Z₄) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        d.FocusSide y hi X x z δ₀ δ ξ a g (V z) := by
  obtain ⟨Y₁,hY₁,hy₁⟩ := h₁
  obtain ⟨Y₂,hY₂,hy₂⟩ := h₂
  obtain ⟨Y₃,hY₃,hy₃⟩ := h₃
  obtain ⟨Y₄,hY₄,hy₄⟩ := h₄
  have hh := hY₄.scale (Real.exp A)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
  refine ⟨_,(((hY₁.norm.add hY₂.norm (by decide)).add hY₃ (by decide)).add hh (by decide)),?_⟩
  filter_upwards [hy₁,hy₂,hy₃,hy₄] with z h₁ h₂ h₃ h₄ hz
  have hi₀ : z ∈ d.room.self_of_nhds.safe (ind i) := by
    intro h
    rcases h with h | h
    · exact hz (Or.inl h)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp h
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  let σ := scaling w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let V := ‖Y₁ z‖+‖Y₂ z‖+Y₃ z+Real.exp A*Y₄ z
  have h₅ := h₃.1
  have h₆ := mul_nonneg (Real.exp_pos A).le h₄.1
  have hV : 0 ≤ V := by unfold V; positivity
  have hp : ‖Y₁ z‖ ≤ V ∧ ‖Y₂ z‖ ≤ V ∧ Y₃ z ≤ V ∧ Real.exp A*Y₄ z ≤ V := by
    unfold V
    constructor
    · linarith only [norm_nonneg (Y₂ z),h₅,h₆]
    exact ⟨by linarith only [norm_nonneg (Y₁ z),h₅,h₆],by linarith only [norm_nonneg (Y₁ z),norm_nonneg (Y₂ z),h₆],by linarith only [norm_nonneg (Y₁ z),norm_nonneg (Y₂ z),h₅]⟩
  have h₀₁ (u : ℝ) : u ≤ ‖u‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
  refine ⟨hV,(h₁ hi₀).trans ((h₀₁ _).trans hp.1),(h₂ hi₀).trans ((h₀₁ _).trans hp.2.1),?_⟩
  intro j hj
  refine ⟨(h₃.2 hz j hj).trans (div_le_div_of_nonneg_right hp.2.2.1 hσ.le),
    (h₄.2 hz j hj).trans ?_⟩
  change Y₄ z/σ ≤ V/σ*Real.exp (-A)
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_comm _ _).trans_le hp.2.2.2) hσ.le

def CoupledCosts (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex)
    (X : TangentV) (x b : UnitTorus) (U δ₀ δ ξ E : ℝ) (a g : EarlierDrift) (Z : ℝ) :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U b)).restrict (S ×ˢ S)
  ∃ V : ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Bound μ 128 V Z ∧
    ∀ᵐ z ∂μ, d.FocusPaid y hi X x b z.1 z.2 U δ₀ δ ξ E a g (V z)

theorem earlier_focus_coupling {hi : i ≤ endIndex} {X : TangentV} (e : s.Shot y)
    (hr : Real.exp y ≤ 1) (he : Real.exp (-A) ≤ E) (hl : (ind i) ≤ s.grid.firstFace y)
    (h₁ : d.SideFund y hi X x a Z₁) (h₂ : d.SideFund y hi X x g Z₂)
    (h₃ : d.SideTail y hi X δ₀ ξ Z₃) (h₄ : d.SideTail y hi X (δ/2) ξ Z₄)
    (h₅ : let S := d.room.self_of_nhds.safe (ind i)
      Bound ((twins W (testing U b)).restrict (S ×ˢ S)) 128
        (fun z => d.focusCorrection hi X b z.1 z.2 (Real.exp y) U E g) Z₅) :
    d.CoupledCosts y hi X x b U δ₀ δ ξ E a g (3*(2*(Z₁+Z₂+Z₃+Real.exp A*Z₄)+Z₅)) := by
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let S' := d.room.self_of_nhds.safe (ind i)
  have hs : S ⊆ S' := by
    intro z hz h
    rcases h with h | h
    · exact hz (Or.inl h)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp h
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hm : MeasurableSet S := d.room.self_of_nhds.safe_meas e.bound
  have hμ : (twins W (testing U b)).restrict (S ×ˢ S) ≤ (twins W (testing U b)).restrict (S' ×ˢ S') :=
    Measure.restrict_mono (Set.prod_mono hs hs) le_rfl
  have hc := (rawInfo W (testing U b)).le
  have hl₁ := Twin.first ν₀ hc
  have hl₂ := Twin.second ν₀ hc
  obtain ⟨V,hV,hv⟩ := earlier_focus_sides hl h₁ h₂ h₃ h₄
  have h₆ := (hV.lift _ hl₁).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have h₇ := (hV.lift _ hl₂).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have hh := ((h₆.add h₇ (by decide)).add (h₅.norm.mono_measure hμ) (by decide)).scale 3
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),←two_mul] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [ae_restrict_mem (hm.prod hm),ae_restrict_of_ae (hl₁.quasiMeasurePreserving.ae hv),
    ae_restrict_of_ae (hl₂.quasiMeasurePreserving.ae hv)] with z hz hv₁ hv₂
  exact FocusPaid.of_sides hr he (hv₁ hz.1) (hv₂ hz.2)
    ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm) (norm_nonneg _)

def focusSideBill (g : EarlierDrift) (A : ℝ) (n : ℕ) (H K₂ σ : ℝ) :=
  focusHeight g A n*H + Real.exp A * (σ*Real.exp (-K₂*A))

theorem earlier_focus_limits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : EarlierDrift) (hZ : 30 ≤ Z) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (_t : d.TrueTable hk e X Z n g₀ K₂) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      scaling w A (Tangent.Radii.radius N A θ 0) X ≤ H →
      ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let B₀ := d.paperMajor X H k
        (∀ x : UnitTorus, d.SideFund y hi X x g
          (focusSideBill g A f B₀ K₂ (scaling w A (Tangent.Radii.radius N A θ 0) X))) ∧
        ∀ (b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
          let S := d.room.self_of_nhds.safe (level s N θ i)
          Bound ((twins W (testing U b)).restrict (S ×ˢ S)) 128
            (fun z => d.focusCorrection hi X b z.1 z.2 (Real.exp y) U E g)
            (focusVariation g A f*(2*B₀)) := by
  intro f
  filter_upwards [earlier_drift_boundary_height W φ m B family g.hκ M,
    earlier_drift_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ)] with N h₁ h₂ h₃
  intro A C y J s w d k hk hr hplate hv hres hl hu hs X e g₀ t H hX hσ a i he B₀
  obtain ⟨hfee,Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  have hH := (norm_nonneg _).trans hX
  have hH' : 0 ≤ B₀ := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hi : i ≤ k := candidate_le _
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have ht := le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) s.pos.le))
  have hY₀ : 1 ≤ A^f := one_le_pow₀ (d.fit.positive.le.trans d.fit.low)
  have hB := hfee a
  dsimp only at hB
  rw [d.point_time e] at hB
  constructor
  · intro x
    have hp := t.panel a
    have hr₀ := s.pos
    have hpr := earlier_pair_rms hp.joint (fun u => hp.read_height u hk.le hH hY₀ hl hc)
      (x,x) (by positivity : 0 < A^3*Real.exp y) g.hκ
    refine earlier_focus_fund (n:=f) hp g (Real.exp_pos _) hH' hB hpr hY ?_
    filter_upwards [hy] with z hz
    have hh := hz a
    dsimp only at hh
    rw [d.point_time e] at hh
    exact hh
  intro b U E hU hE
  have hm := (one_le_div (Real.exp_pos _)).mpr hU
  have hμ := (div_mul_cancel₀ U (Real.exp_pos y).ne').le
  have hw₀ := h₁ d hr hplate hv X (hX.trans ht) (hσ.trans ht)
    hk hi hZ hY₀ hl hc hb (b,b) hm hμ
  exact earlier_focus_correction (n:=f) (hi:=he) (X:=X) (d:=d)
    g (Real.exp_pos _) hH' ((Real.exp_pos _).le.trans hU) hE hB hw₀

#print axioms earlier_focus_coupling
#print axioms earlier_focus_limits

end Board
end Gauge
end Critical.Shield.Method.Vary