import PaperAlignment.EarlierBriefPanel
import PaperAlignment.EarlierBriefDriftRaw

/-! Actual paired drift estimates with the input row measured at one sixteenth of the earlier heat time and the output sampled at any fixed short heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefDriftUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {η₀ : ℝ} {hd₀ : 0 < η₀}
local notation "UV" => UnitTorusL2
variable {d} in
theorem brief_drift_price_pair {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ} (hR : 0 ≤ R)
    (hu : Alarm.Thermal.Slender y)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd₀ d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z') :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (shortNormal a hd₀ u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    let δ := Real.exp (-(g.α*(R/Real.exp y)))
    ‖pair z T - pair z' T‖ ≤ 2*(σ * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
      (W*δ)) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T‖)) := by
  intro b a input pair T σ hσ W δ
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hα := g.hα
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he' : Real.exp (-(g.α*(R/Real.exp y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hh := ShellBill.earlier_drift_energy (p:=p) hr hu.1 g.hκ
    (by positivity : 0 < g.L*A^3/b.S^2) he (Real.exp_pos _) he'
    (h p.1 (by simp)).2.1 (h p.2 (by simp)).1
      (h p.1 (by simp)).2.2 (h p.2 (by simp)).2.2 T
  have ht₀ := Shot.warm_pos b.positive
  let V := Real.sqrt (Shot.Thermal.energy ht₀ T
    (taperLeg p.1 (Real.exp y) g.κ) (taperLeg p.2 (Real.exp y) g.κ))
  have hW : W*δ = (b.S^3/σ)*(V*δ) := by
    unfold W
    rw [earlier_report_tapered _ T p _ _ hσ,mul_assoc]
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hp := leg_price (L:=g.L*A^2) (κ:=g.κ) (A:=A) ha hb hσ ht (mul_nonneg hV hδ)
    (norm_nonneg T) (Real.exp_pos (-(g.γ*A^2))).le hW
    (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])
  have hh' : ‖⟪input z p.1,T (input z p.2)⟫_ℂ - ⟪input z' p.1,T (input z' p.2)⟫_ℂ‖ ≤
      2*((Real.exp g.κ*(g.L*A^3/b.S^2))^2*V*δ +
        3*(g.L*A^3/b.S^2)^2*Real.exp (-(g.γ*A^2))*‖T‖) := hh
  have ht₂ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ a.S^3*b.base^2 by positivity)
  rw [show g.L*A^3 = g.L*A^2*A by ring,mul_assoc _ V δ,
    mul_left_comm (a.S^3*b.base^2) 2] at ht₂
  unfold pair
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ a.S^3*b.base^2 by positivity)]
  refine ht₂.trans (mul_le_mul_of_nonneg_left (hp.trans_eq ?_) (by norm_num))
  unfold pulsePrice pulseLoss
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']


variable {d} in
theorem brief_drift_single {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ}
    (hu : Alarm.Thermal.Slender y)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd₀ d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z') :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (shortNormal a hd₀ u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    ‖pair z' T‖ ≤ σ * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
      W) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T‖) := by
  intro b a input pair T σ hσ W
  have ha := a.positive
  have hb := b.positive
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.hγ.le (sq_nonneg _)))
  obtain ⟨f,hf,huf⟩ := (h p.1 (by simp)).2.1
  obtain ⟨u,hg,hv⟩ := (h p.2 (by simp)).2.1
  rw [show g.L*A^3 = g.L*A^2*A by ring] at hf hg huf hv
  have hh := earlier_leg_perturb (Shot.warm_pos b.positive) (Real.exp_pos _) hu.1 g.hκ
    hf hg huf hv he T
  unfold pair
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ a.S^3*b.base^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg ha.le 3)
    (sq_nonneg _))).trans ((leg_price ha hb hσ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (earlier_report_tapered hb T p
        (Real.exp y) g.κ hσ)
      (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])).trans_eq ?_)
  unfold pulsePrice pulseLoss W
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']

variable {d} in
theorem brief_drift_change {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ} (hR : 0 ≤ R)
    (hu : Alarm.Thermal.Slender y)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd₀ d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z') :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (shortNormal a hd₀ u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    ∀ (X : TangentV) {σ : ℝ}, 0 < σ →
    let W (T : Op) := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    let T := d.current hi hi X
    let δ := Real.exp (-(g.α*(R/Real.exp y)))
    let φ := pulsePrice a.S b.S (g.L*A^2) A g.κ
    let ψ := pulseLoss a.S b.S (g.L*A^2) A g.γ
    ‖d.shortPointOld e hd₀ hi X z p-d.shortPointOld e hd₀ hi X z' p‖ ≤
      2*(σ * (φ*(W (T z)*δ)) + ψ * (b.S*‖T z‖)) +
      (σ * (φ*W (T z-T z')) + ψ * (b.S*‖T z-T z'‖)) := by
  intro b a input pair X σ hσ W T δ φ ψ
  have hh := brief_drift_price_pair (d:=d) (p:=p) (hi:=hi) (e:=e) hR hu hl h (T z) hσ
  have hh' := brief_drift_single (d:=d) (p:=p) (hi:=hi) (e:=e) hu hl h (T z-T z') hσ
  rw [d.brief_old_pair e hd₀ hi X z p,d.brief_old_pair e hd₀ hi X z' p]
  change ‖pair z (T z)-pair z' (T z')‖ ≤ _
  rw [show pair z (T z)-pair z' (T z') = pair z (T z)-pair z' (T z) + pair z' (T z-T z') by
    unfold pair
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub];abel]
  exact (norm_add_le _ _).trans (add_le_add hh hh')


variable {K₂ Z : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
include P W in
theorem brief_drift_symmetry {d : Board s w N θ M} {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g : EarlierDrift} {g₀ : TrueRule q}
    (b : BriefFullRule q hd₀) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    (hdA : 1/η₀+1 ≤ A) (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (index : Fin (2*(2*n)+1))
    {z z' : ℕ → Ω} {p : PT} :
    let i := candidate θ (chosenPower Z) k index
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) index.val).trans hk.le
    Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i → rad i ≤ Real.exp y/(n₀)^Z →
    (∀ v, v = z ∨ v = z' → ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      (d.room.self_of_nhds).Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) →
    ∀ x : UnitTorus, ∀ R : ℝ, 0 ≤ R → g.briefTest hd₀ d.room.self_of_nhds e.bound e.arc R x z z' →
    (∀ u ∈ ({p.1,p.2} : Set UnitTorus), BriefColumnsAt (d:=d) e hi b u z' z) ∧
    (dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
      ∃ hj : (ind i) ≤ s.grid.firstFace y, ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
        g.briefColumns hd₀ d.room.self_of_nhds hj e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z z') := by
  intro i hi hal hau hv x R _ hs
  have his : i ≤ k := candidate_le _
  obtain ⟨_,hl',hu'⟩ := shot_between (Ω:=Ω) (P:=P) (W:=W) (s:=s) (d:=d) hk hl hu
  have hi'' := (d.level_le hk.le his hr).trans hl'
  have hb := d.brief_scale_separation hi e hA hZ hd₀ hdA hau
  refine ⟨?_,?_⟩
  · intro u hm
    have H := b.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi).arc e.arc (by linarith only [hA]) t.slender hb u z'
      (d.point_vacant hi hu hu' (hv z' (.inr rfl) u hm))
    exact ⟨H.1,fun v T hT hv' => H.2 hT hv' z
      (d.point_vacant hi hu hu' (hv z (.inl rfl) u hm))⟩
  intro hx hx'
  refine ⟨hi'',?_⟩
  have hc : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd₀ d.room.self_of_nhds hi'' e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z' := by
    intro u hu₀
    have hh v (hw : v = z ∨ v = z') := d.point_vacant hi hu hu' (hv v hw u hu₀)
    have hxu : dist x u ≤ R/240 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu₀
      rcases hu₀ with rfl|rfl
      · exact hx
      exact hx'
    exact hs hi'' (s.scheduled d.fit d.small hi).arc hb u hxu
      (hh z (.inl rfl)) (hh z' (.inr rfl))
  exact hc


variable {X : TangentV} {g : EarlierDrift} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
variable {d} in
theorem brief_drift_side {hi : i ≤ endIndex} {e : s.Shot y} (hp : d.Panel hi X)
    (hu : Alarm.Thermal.Slender y) (hl : (ind i) ≤ s.grid.firstFace y)
    (p : PT) {R H ε : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    {Y : (ℕ → Ω) → ℝ} (hY : Bound ν₀ 256 Y ε)
    (hY' : ∀ᵐ z ∂ν₀, let b := d.site hi
      pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖d.current hi hi X z‖) ≤
        (scaling w A (r₀) X)*Y z)
    (hc : let C₀ := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
      C₀*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤ A^(n*2*5+127))
    (hv : Bound ν₀ 128 (hp.paired p (Real.exp y) g.κ)
      (radialCost g.hκ*(Real.exp y)^4*(A^n*H/(scaling w A (r₀) X)))) :
    let T := d.current hi hi X
    let S := d.room.self_of_nhds.safe (ind i)
    let W₀ (z : (ℕ → Ω) × (ℕ → Ω)) := d.driftReading hi X p (Real.exp y) g.κ (T z.1-T z.2)
    Bound (μ.restrict (S ×ˢ S)) 128 W₀
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(R/Real.exp y)))*(2*(A^n*H)/(scaling w A (r₀) X)))) →
    ∃ V : ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Bound (μ.restrict (S ×ˢ S)) 128 V
      (driftPrice g A n (R/Real.exp y) H ((scaling w A (r₀) X)*ε)) ∧ ∀ᵐ z ∂μ.restrict (S ×ˢ S),
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), g.briefColumns hd₀ d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
      ‖d.shortPointOld e hd₀ hi X z.1 p - d.shortPointOld e hd₀ hi X z.2 p‖ ≤ V z := by
  intro T S W₀ hW
  let b := d.site hi
  let a := d.point e
  let φ₀ := pulsePrice a.S b.S (g.L*A^2) A g.κ
  let ψ₀ := pulseLoss a.S b.S (g.L*A^2) A g.γ
  have ha := a.positive
  have hb := b.positive
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hφ : 0 ≤ φ₀ := by unfold φ₀ pulsePrice; positivity
  have hψ : 0 ≤ ψ₀ := by unfold ψ₀ pulseLoss; positivity
  obtain ⟨h₃,h₄⟩ := earlier_drift_prices g (d.fit.positive.le.trans d.fit.low)
    (Real.exp_pos _) hφ hH hσ hc ((hv.lift _ h₁).mono_measure Measure.restrict_le_self) hW
  have h₅ := (hY.limit (by decide : 128 ≤ 256)).scale (scaling w A (r₀) X)
  rw [Real.norm_of_nonneg hσ.le] at h₅
  have h₆ := (h₅.lift _ h₁).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have h₇ := (h₅.lift _ h₂).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have h₈ := ((h₃.add h₆ (by decide)).scale 2).add (h₄.add (h₆.add h₇ (by decide))
    (by decide)) (by decide)
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₈
  have hm : MeasurableSet S := d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hi).bound
  refine ⟨_,h₈,?_⟩
  filter_upwards [ae_restrict_mem (hm.prod hm),ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hp.actual),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hY'),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hY')] with z hz hv hY₁ hY₂ hcols
  have he : hp.paired p (Real.exp y) g.κ z.1 =
      d.driftReading hi X p (Real.exp y) g.κ (T z.1) := by
    unfold Panel.paired driftReading
    congr 1
    funext u
    rw [hv u,Set.indicator_of_mem (show z.1 ∈ d.room.self_of_nhds.safe (ind i) from hz.1)]
    rfl
  refine (brief_drift_change (hd₀:=hd₀) (d:=d) (e:=e) (p:=p) (hi:=hi) hR hu hl hcols X hσ).trans ?_
  simp only [Function.comp_apply,smul_eq_mul,he]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hY₁) (by norm_num))
    (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb.le) hψ).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add hY₁ hY₂


open Tangent.Match Alarm.OffBall
variable {d} {U H : ℝ}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

def BriefDriftCover (g : EarlierDrift) (hd₀ : 0 < η₀) {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT) (R U H : ℝ) : Prop :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
  ∃ V : Pairs → ℝ, Bound μ 128 V
    (driftAmount g A n (largePower θ (chosenPower Z) (2*n)) (R/Real.exp y)
      (d.paperMajor X H k) (H*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂μ, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      ∀ hl : (ind i) ≤ s.grid.firstFace y,
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
        g.briefColumns hd₀ d.room.self_of_nhds hl e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
      ‖d.shortPointOld e hd₀ hi X z.1 p - d.shortPointOld e hd₀ hi X z.2 p‖ ≤ V z

theorem brief_drift_idle {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    (hH : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X = 0) : BriefDriftCover g hd₀ t p R U H := by
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hc := radialCost_nn (half_pos g.hκ)
  have hc' := radialCost_nn g.hκ
  have hA := s.pos
  refine ⟨_,(Bound.zero (H:=ℝ)).mono ?_,?_⟩
  · unfold driftAmount driftPrice driftHeight driftDifference
    positivity
  let I := Fin (2*(2*n)+1)
  have hi (a : I) : candidate θ (chosenPower Z) k a ≤ endIndex :=
    (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
  have hm := (rawInfo W (testing U p.1)).le
  have h := ae_all_iff.mpr (fun a : I => d.prior_idle (hi a) (hi a) hv)
  filter_upwards [ae_restrict_of_ae ((Twin.first ν₀ hm).quasiMeasurePreserving.ae h),
      ae_restrict_of_ae ((Twin.second ν₀ hm).quasiMeasurePreserving.ae h)] with z hz hz' a j hj _ _
  refine (norm_sub_le _ _).trans ?_
  rw [d.brief_old_pair e hd₀ hj X z.1 p,d.brief_old_pair e hd₀ hj X z.2 p,hz a,hz' a]
  simp

theorem brief_drift_pack {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    (hσ : (scaling w A (r₀) X) ≤ H) :
    (∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      ∃ hl : (ind i) ≤ s.grid.firstFace y,
      let S := d.room.self_of_nhds.safe (ind i)
      let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
      ∃ V : Pairs → ℝ, Bound μ 128 V
        (driftPrice g A (largePower θ (chosenPower Z) (2*n)) (R/Real.exp y) (d.paperMajor X H k)
          ((scaling w A (r₀) X)*Real.exp (-K₂*A))) ∧
        ∀ᵐ z ∂μ, (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          g.briefColumns hd₀ d.room.self_of_nhds hl e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
          ‖d.shortPointOld e hd₀ hi X z.1 p - d.shortPointOld e hd₀ hi X z.2 p‖ ≤ V z) →
    BriefDriftCover g hd₀ t p R U H := by
  intro h
  unfold BriefDriftCover
  intro S μ
  let I := Fin (2*(2*n)+1)
  choose hl V hV hv using h
  have hm (a : I) : μ ≤ (twins W (testing U p.1)).restrict
      (d.room.self_of_nhds.safe (ind (candidate θ (chosenPower Z) k a)) ×ˢ
       d.room.self_of_nhds.safe (ind (candidate θ (chosenPower Z) k a))) := by
    refine Measure.restrict_mono ?_ le_rfl
    intro z hz
    exact ⟨Shot.later_safe (h₀) (hl a) hz.1,Shot.later_safe (h₀) (hl a) hz.2⟩
  have hV' := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => ((hV a).mono_measure (hm a)).norm)
  rw [Finset.card_univ,Fintype.card_fin] at hV'
  refine ⟨_,hV'.mono ?_,?_⟩
  · unfold driftAmount driftPrice
    have hu := mul_le_mul_of_nonneg_right hσ (Real.exp_pos (-K₂*A)).le
    gcongr
  filter_upwards [ae_all_iff.mpr (fun a : I => (ae_mono (hm a)) (hv a))] with z hz a j hj hl' hcols
  exact ((hz a hcols).trans (le_abs_self (V a z))).trans
    (Finset.single_le_sum (f:=fun a => ‖V a z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))


theorem brief_drift_physical (hd₀ : 0 < η₀) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m) (hh : 103 < m.H)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : EarlierDrift) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) {H : ℝ},
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (p : PT) {R U : ℝ}, Real.exp y ≤ R → R ≤ U → BriefDriftCover g hd₀ t p R U H := by
  filter_upwards [earlier_drift_boundary_height W φ m B family g.hκ M,
    earlier_drift_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ),reserve_even (by decide : 0 < 128) W φ m B hh]
    with N h₁ h₂ h₃ h₄
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hX p R U hR hU
  have hH := hX.nn
  by_cases hv₀ : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact brief_drift_idle t p hH hv₀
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
  refine brief_drift_pack t p (hX.scale hv₀) ?_
  intro a i he'
  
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
  have hidx := (d.level_le hk.le hi hr).trans (d.shot_between hk hl hu).2.1
  let hp := t.panel a
  have hY₀ : 1 ≤ A^f := one_le_pow₀ (d.fit.positive.le.trans d.fit.low)
  have hpr := earlier_pair_rms hp.joint (fun u => hp.read_height u hk.le hH hY₀ hl hc)
    p (Real.exp_pos y) g.hκ
  have hm : 1 ≤ R/Real.exp y := (one_le_div (Real.exp_pos _)).mpr hR
  have hmu : R/Real.exp y*Real.exp y ≤ U :=
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le.trans hU
  have hw₀ := h₁ d hr hplate hv X hX' hscale hk hi hZ hY₀ hl hc hb p hm hmu
  have hμ := (OffBall.rawInfo W (testing U p.1)).le
  refine ⟨hidx,brief_drift_side (hd₀:=hd₀) (g:=g) (n:=f) (e:=e) hp t.slender hidx p
    ((Real.exp_pos _).le.trans hR) ((d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH))
    (Twin.first ν₀ hμ) (Twin.second ν₀ hμ) hY ?_ (hfee a) hpr hw₀⟩
  exact hy.mono fun z hz => hz a



#print axioms brief_drift_physical
#print axioms brief_drift_symmetry


end Board
end Gauge
end Critical.Shield.Method.Vary
end