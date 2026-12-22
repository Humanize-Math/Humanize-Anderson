import PaperAlignment.EarlierBriefJoin
import PaperAlignment.EarlierTrialMotion

/-! The boundary panels use the same physical smoothed integral as the existing L^128 majorant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefPanelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 6800000
set_option Elab.async false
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
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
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


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X






open Tangent.Match
variable {δ : ℝ} {hδ : 0 < δ}

def BriefFullRuleData (g : BriefFullRule q hδ) : EarlierDrift :=
  ⟨g.L,g.κ,g.γ,g.α,g.hL,g.hκ,g.hγ,g.hα⟩

theorem Panel.brief_paired_bill {hi : i ≤ endIndex} (hp : d.Panel hi X)
    (hu : Alarm.Thermal.Slender y) (g : BriefFullRule q hδ) (e : s.Shot y) :
    let b := d.site hi
    let T := d.current hi hi X
    let a := d.point e
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind i) →
      ∀ (p : PT) (z' : ℕ → Ω),
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), BriefColumnsAt (d:=d) e hi g u z z') →
      ‖d.shortPointOld e hδ hi X z p‖ ≤ (σ₀) * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
        hp.paired p (Real.exp y) g.κ z) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T z‖) := by
  intro b T a
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.hγ.le (sq_nonneg _)))
  filter_upwards [hp.paired_eq] with z hz hs p z' hc
  obtain ⟨f,hf,huf⟩ := (hc p.1 (by simp)).1
  obtain ⟨u,hg,hv⟩ := (hc p.2 (by simp)).1
  rw [show g.L*A^3 = g.L*A^2*A by ring] at hf hg huf hv
  have h := earlier_leg_perturb (Shot.warm_pos b.positive) (Real.exp_pos _) hu.1 g.hκ
    hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [d.brief_old_pair e hδ hi X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ a.S^3*b.base^2 by have := a.positive; positivity)]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg a.positive.le 3)
    (sq_nonneg _))).trans ((leg_price a.positive b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs p (Real.exp y) g.κ)
      (show b.S*‖T z‖ ≤ (σ₀)*((b.S*‖T z‖)/(σ₀)) by rw [mul_div_cancel₀ _ hs₀.ne'])).trans_eq ?_)
  unfold pulsePrice pulseLoss
  rw [mul_add,mul_left_comm (σ₀) (_*Real.exp _) (_/(σ₀)),mul_div_cancel₀ _ hs₀.ne']


def briefPanelPrice (g : BriefFullRule q hδ) (A : ℝ) (n : ℕ) (u : ℝ) :=
  radialCost (half_pos g.hκ)*A^(n*2*5+127+n)*Real.exp (-(g.κ/6*(u-1)))

theorem brief_panel_unit {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} {g : BriefFullRule q hδ} {t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂}
    (hfee : ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        let b := d.site hi
        let C₀ := pulsePrice (d.point e).S b.S (g.L*A^2) A g.κ
        C₀*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤ A^((largePower θ (chosenPower Z) (2*n))*2*5+127))
    (a : Fin (2*(2*n)+1)) (p : PT) {u H : ℝ} (hH : 0 ≤ H)
    (h : Bound ν₀ 128 ((t.panel a).paired p (Real.exp y) g.κ)
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(u-1)))*(A^((largePower θ (chosenPower Z) (2*n)))*d.paperMajor X H k/(scaling w A (r₀) X))))) :
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
    let C₀ := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
    Bound ν₀ 128 (fun z => (scaling w A (r₀) X)*(C₀*(t.panel a).paired p (Real.exp y) g.κ z))
      (briefPanelPrice g A (largePower θ (chosenPower Z) (2*n)) u*d.paperMajor X H k) := by
  intro i hi C₀
  have hc : 0 ≤ C₀ := by
    have := (d.point e).positive
    have hi' := (d.site hi).positive
    unfold C₀ pulsePrice
    positivity
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  simp_rw [←mul_assoc (scaling w A (r₀) X)]
  exact (h.scale ((scaling w A (r₀) X)*C₀)).mono (earlier_panel_charged (d.fit.positive.le.trans d.fit.low)
    (Real.exp_pos _) hc (radialCost_nn _) hh (Shot.factor_pos A (r₀) w.2.1.2.1 X) (hfee a))


def briefPanelAmount (g : BriefFullRule q hδ) (A : ℝ) (n f : ℕ) (u H ε : ℝ) :=
  (↑(2*(2*n)+1:ℕ))*(briefPanelPrice g A f u*H)+ε

def BriefPanelCover {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} (g : BriefFullRule q hδ) (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT) (u H : ℝ) : Prop :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V
    (briefPanelAmount g A n (largePower θ (chosenPower Z) (2*n)) u (d.paperMajor X H k) ((scaling w A (r₀) X)*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      z ∈ d.good → ∀ z' : ℕ → Ω,
      (∀ x ∈ ({p.1,p.2} : Set UnitTorus), BriefColumnsAt (d:=d) e hi g x z z') →
      ‖d.shortPointOld e hδ hi X z p‖ ≤ V z

theorem brief_panel_cover {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} (g : BriefFullRule q hδ) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    (hfee : ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        let b := d.site hi
        let C₀ := pulsePrice (d.point e).S b.S (g.L*A^2) A g.κ
        C₀*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤ A^((largePower θ (chosenPower Z) (2*n))*2*5+127))
    {u H : ℝ} (hH : 0 ≤ H)
    (h : ∀ a : Fin (2*(2*n)+1), Bound ν₀ 128 ((t.panel a).paired p (Real.exp y) g.κ)
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(u-1)))*(A^((largePower θ (chosenPower Z) (2*n)))*d.paperMajor X H k/(scaling w A (r₀) X)))))
    (Y : (ℕ → Ω) → ℝ) (hY : Bound ν₀ 256 Y (Real.exp (-K₂*A)))
    (hY' : ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤ (scaling w A (r₀) X) * Y z) :
    BriefPanelCover g t p u H := by
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < endIndex := (candidate_le (p := chosenPower Z) (θ := θ)
    (k := k) a.val).trans_lt hk
  let V (a : I) (z : ℕ → Ω) :=
    (scaling w A (r₀) X)*(pulsePrice (d.point e).S (d.site (hi a).le).S (g.L*A^2) A g.κ *
      (t.panel a).paired p (Real.exp y) g.κ z)
  have hc : ∀ a : I, Bound ν₀ 128 (V a) (briefPanelPrice g A (largePower θ (chosenPower Z) (2*n)) u*d.paperMajor X H k) :=
    fun a => brief_panel_unit (g:=g) (t:=t) hfee a p hH (h a)
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hw := (hY.limit (by decide : 128 ≤ 256)).scale (scaling w A (r₀) X)
  rw [Real.norm_of_nonneg hσ.le] at hw
  have hb := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => (hc a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hb
  refine ⟨_,hb.add hw (by decide),?_⟩
  have hu := ae_all_iff.mpr (fun a : I => (t.panel a).brief_paired_bill t.slender g e)
  filter_upwards [hY',hu] with z hz ht a j hj hg z' hcol
  refine (ht a (d.safe _ (hi a) hg) p z' hcol).trans (add_le_add ?_ (hz a))
  exact (le_abs_self (V a z)).trans (Finset.single_le_sum (f:=fun a => ‖V a z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a))


def BriefSupported {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} (g : BriefFullRule q hδ) (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT) (u H : ℝ) : Prop :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V
    (briefPanelAmount g A n (largePower θ (chosenPower Z) (2*n)) u (d.paperMajor X H k) (H*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      z ∈ d.good → ∀ z' : ℕ → Ω,
      (∀ x ∈ ({p.1,p.2} : Set UnitTorus), BriefColumnsAt (d:=d) e hi g x z z') →
      ‖d.shortPointOld e hδ hi X z p‖ ≤ V z

theorem brief_supported_idle {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} (g : BriefFullRule q hδ) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    {u H : ℝ} (hH : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X = 0) :
    BriefSupported g t p u H := by
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hc := radialCost_nn (half_pos g.hκ)
  have hA := s.pos
  refine ⟨_,(Bound.zero (H:=ℝ)).mono ?_,?_⟩
  · unfold briefPanelAmount briefPanelPrice
    positivity
  let I := Fin (2*(2*n)+1)
  have hi (a : I) : candidate θ (chosenPower Z) k a ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
  filter_upwards [ae_all_iff.mpr (fun a : I => d.prior_idle (hi a) (hi a) hv)] with z hz a j hj _ _ _
  rw [d.brief_old_pair e hδ hj X z p,hz a]
  simp

theorem brief_supported_live {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q} (g : BriefFullRule q hδ) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    {u H : ℝ} (hH : TrialBudget s w (r₀) X H) (hv : forward (r₀) w.2.1.2.1 X ≠ 0)
    (h : BriefPanelCover g t p u H) : BriefSupported g t p u H := by
  obtain ⟨V,hV,hv'⟩ := h
  exact ⟨V,hV.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hH.scale hv) (Real.exp_pos _).le)),hv'⟩


theorem brief_panel_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m) (hh : 103 < m.H)
    (B M K₂ θ Z : ℝ) (n : ℕ) {δ : ℝ} {hδ : 0 < δ} (g : BriefFullRule q hδ) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) {H : ℝ},
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → BriefSupported g t p u H := by
  filter_upwards [earlier_panel_separation W φ m B family g.hκ,
    earlier_drift_residual W φ m B M K₂ θ Z n (BriefFullRuleData g) hZ,
    eventually_ge_atTop (10:ℝ),reserve_even (by decide : 0 < 128) W φ m B hh]
    with N h₁ h₂ h₃ h₄
  intro A C y J s w d k hk hr hw hx hl hu hs X e g₀ t H hX p u hd
  have hH := hX.nn
  by_cases hv₀ : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact brief_supported_idle g t p hH hv₀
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
  have hres : d.ThermalReserve 256 := h₄ d hw' hv
  obtain ⟨hfee,Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  refine brief_supported_live g t p hX hv₀ (brief_panel_cover g t p hfee hH ?_ Y hY hy)
  intro a
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have he := hi.trans hk.le
  let f := largePower θ (chosenPower Z) (2*n)
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have hX' := hX.global
  have hscale := (balancing_norm (w:=w) s.pos.le hv₀).trans hX'
  exact h₁ d hr hw' hv X hX' hscale hk hi (t.panel a) hZ
    (one_le_pow₀ (d.fit.positive.le.trans d.fit.low)) hl hc hb p hd


#print axioms brief_panel_physical


end Board
end Gauge
end Critical.Shield.Method.Vary
end