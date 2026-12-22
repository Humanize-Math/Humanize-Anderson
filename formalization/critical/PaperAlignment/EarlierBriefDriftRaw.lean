import PaperAlignment.EarlierBriefFull
import PaperAlignment.EarlierDriftInputs
import Critical.AnnulusFreeGradientTwinChange

/-! Local drift comparisons for a freely chosen output heat ratio. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance briefRawShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay



private theorem brief_twin_cost {e D M : ℝ} (hd : 0 < δ) (hw : 0 < w)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D) (he : 0 ≤ e) (hu : e ≤ 1) :
    5*(w^2*(2*(M*w⁻¹^2*e)/δ + D*(C*w⁻¹^2+2*(M*w⁻¹^2*e))/δ^2)) ≤
      (10*M/δ+5*(C+2*M)/δ^2)*(e+D) := by
  calc
    _ = 10*M/δ*e + 5*(C+2*M*e)/δ^2*D := by field_simp; ring
    _ ≤ 10*M/δ*e + 5*(C+2*M)/δ^2*D := by
      have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 2*M) hu
      gcongr
    _ ≤ _ := by
      rw [mul_add _ e D]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ he) (mul_le_mul_of_nonneg_right ?_ hD)
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)

theorem brief_drift_shell {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = σ*w^2 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w → ∀ {D : ℝ}, 0 ≤ D →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        w^2*‖p.U (u:UnitTorusL2)-q.U (u:UnitTorusL2)‖ ≤ D*‖(u:UnitTorusL2)‖) →
      let f := physicalHeatVector ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*(Real.exp (-(γ*R))+D) := by
  have ht : DiagonalTail σ σ := diagonal_tail hσ _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources hσ
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let M := (Real.exp (1+κ)+1)*C
  have hM : 0 < M := by unfold M; positivity
  refine ⟨10*M/δ+5*(C+2*M)/δ^2,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq x y R hR hx D hD hsame f
  have h₁ : σ*w^2 = t := ht'.symm
  have h₂ : 4*t ≤ 1 := by linarith only [ht',mul_le_mul_of_nonneg_right hσ' (sq_nonneg w),pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.heat y) (he.short y _ hm)
  rw [show 48*(R/48*w) = R*w by ring,show min κ γ*(R/48) = min κ γ/48*R by ring,
    ← mul_assoc (Real.exp (1+κ)+1) C] at hh
  refine ((hl hw hu hπ hG p hp).twin_drift (hl hw hu hπ hG q hq) hd hh
    (he.heat y) hD hsame).trans ?_
  exact brief_twin_cost hd hw hC.le hM.le hD (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end Critical.Shield.Alarm

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

theorem brief_drift_columns {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω} {D : ℝ}, 0 ≤ D →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        (Real.exp t)^2*‖s.potentialAt l w z (u:H) - s.potentialAt l w z' (u:H)‖ ≤ D*‖(u:H)‖) →
      let a := h.contact hl ht
      ∀ {τ : ℝ} (hτ : 0 < τ), τ = σ*a.S →
        ‖a.G z (physicalHeatVector hτ y) - a.G z' (physicalHeatVector hτ y)‖ ≤
          C*(Real.exp (-(γ*(R/Real.exp t)))+D) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.brief_drift_shell hσ hσ' q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' D hD he a τ hτ hτ'
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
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
  rw [show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 hτ (by rw [hτ',hy]) h.cube p p' h₁ h₂ hρ hxy hD hh


theorem brief_raw_inputs {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      let a := h.contact hj.le ht
      let F := C*Real.exp (-(γ*(R/Real.exp t)))/a.S
      ∀ᵐ p ∂twins W (testing U x),
        Board.EarlierOn x R (a.b.V p.2-a.b.V p.1) F ∧
        ∀ y, dist x y ≤ R/240 →
          ‖a.G p.2 (shortNormal a hσ y) - a.G p.1 (shortNormal a hσ y)‖ ≤ F := by
  obtain ⟨D,L,θ,hD,hL,hθ,hf⟩ := matched_forms W φ m B hp
  obtain ⟨C,δ,hC,hδ,hg⟩ := brief_drift_columns hσ hσ' q
  let γ := min θ δ
  let K := L + 2*C*(1+L)
  have hk : 0 < K := by unfold K; positivity
  have hk' : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨D,K,γ,hD,hk,hγ,?_⟩
  filter_upwards [hf] with A he s w h j hj t ht hs x R U hR hu a F
  have hr := Real.exp_pos t
  have hr' := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ha := a.positive
  have hb := a.base_pos
  have ht' : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have h₀ : a.S ≤ 1 := ht'.trans_le (pow_le_one₀ hr.le hs.1)
  have h₁ : a.base⁻¹ ≤ 2/a.S := by
    rw [le_div_iff₀ ha, inv_mul_le_iff₀ hb, mul_comm]
    exact Tangent.Reading.base_lower a h₀
  let η := R/Real.exp t
  have hη : 0 ≤ η := div_nonneg hr'.le hr.le
  let E := Real.exp (-(γ*η))
  have hl : Real.exp (-(θ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hη))
  have hd : Real.exp (-(δ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hη))
  filter_upwards [h.twin_region hj x hu] with p hm
  have hv := he h hj ht hR hm
  constructor
  · intro f hc
    exact (hv f hc).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hk' hl (Real.exp_pos _).le hk.le) ha.le) (norm_nonneg _))
  intro y hy
  let J := L*Real.exp (-(θ*η))
  have hj' : 0 ≤ J := by unfold J; positivity
  have hc : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
      (Real.exp t)^2*‖s.potentialAt j w p.2 (u:H)-s.potentialAt j w p.1 (u:H)‖ ≤ J*‖(u:H)‖ := by
    intro u hU
    have hh := hv u hU
    rw [h.potential,h.potential,← ht']
    rw [ContinuousLinearMap.sub_apply] at hh
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans_eq (by
      change a.S*(J/a.S*‖(u:H)‖) = _
      field_simp)
  have h₂ := hg h hj.le ht hs hr'.le hy hj' hc (mul_pos hσ a.positive) rfl
  rw [shortNormal,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he' : Real.exp (-(δ*η))+J ≤ (1+L)*E := by
    rw [add_mul,one_mul]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hl hL.le)
  refine (mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left he' hC.le))
    (norm_nonneg _) (by positivity)).trans ?_
  have hh : 2*C*(1+L) ≤ K := le_add_of_nonneg_left hL.le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ E from (Real.exp_pos _).le)) ha.le)
  ring



open Alarm.Thermal
private theorem brief_drift_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t} {f : H}
    {x : UnitTorus} {r κ D : ℝ} (he : s = t) (h : Board.LocalLeg hs f x r κ D) :
    Board.LocalLeg ht f x r κ D := by
  cases he
  exact h

/-- Removing the earlier heat from the free returned columns preserves
exponential localization of their difference. -/
theorem brief_drift_chill (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∃ D κ : ℝ, 0 ≤ D ∧ 0 < κ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {y : UnitTorus} {R : ℝ}, 0 ≤ R →
      ∀ {z z' : ℕ → Ω},
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      ‖a.G z (shortNormal a hσ y) - a.G z' (shortNormal a hσ y)‖ ≤ C*Real.exp (-(γ*(R/Real.exp t)))/a.S →
      Board.LocalLeg (warm_pos b.positive) (briefChilled a b hσ y z - briefChilled a b hσ y z')
        y (Real.exp t) κ (D*Real.exp (-(γ/2*(R/Real.exp t)))/b.S^2) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,η,hD,hη,hp⟩ := Alarm.short_warm_shell q.beta hc hσ hσ'
  obtain ⟨T,κ,hT,hκ,hk⟩ := shifted_free (half_pos hη)
  refine ⟨T*(2*D+C),κ,by positivity,hκ,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs y R hR z z' a b hba he
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  have hb : b.S = Real.exp u^2 := by change time (-u) = _;rw [time,neg_neg]
  let E := Real.exp (-(γ/2*(R/Real.exp t)))
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let v (z : ℕ → Ω) := a.G z (shortNormal a hσ y)
  have h₁ (z : ℕ → Ω) : Alarm.Thermal.Profile (v z) y (Real.exp t) (D/radiusTime t) η := by
    have hu : a.S ≤ 1 := hy.trans_le (pow_le_one₀ (Real.exp_pos _).le hs.1)
    have h₀ := hp (Real.exp_pos _) hs.1 hs.2 (mul_pos hσ a.positive) (by rw [hy])
      h.cube (a.medium h.cube z rfl hy) (h.prior_prepared hl ht (Real.exp_pos _) hy z)
        a.base_pos (hy.symm.trans_le (Tangent.Reading.base_lower a hu)) y
    rw [show D/radiusTime t = D*(Real.exp t)⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) y (R*Real.exp t) from hu) hu'
  have h₂ : ‖v z - v z'‖ ≤ C/radiusTime t * E^2 := by
    refine he.trans_eq ?_
    unfold E
    rw [sq (Real.exp (-(γ/2*(R/Real.exp t)))),←Real.exp_add,
      show -(γ/2*(R/Real.exp t)) + -(γ/2*(R/Real.exp t)) = -(γ*(R/Real.exp t)) by ring,
      hy]
    unfold radiusTime
    ring
  have hh := (h₁ z).twin_sub (h₁ z') (Real.exp_pos _).le he'
    (div_nonneg hC.le (by unfold radiusTime;positivity)) h₂
  rw [show (2*(D/radiusTime t)+C/radiusTime t)*E = (2*D+C)*E/radiusTime t by ring] at hh
  have hh' : 4*radiusTime u ≤ radiusTime t := by rw [hy,hb] at hba; exact hba
  have h₃ := hk hs hh' h.cube hh
  rw [←mul_assoc T] at h₃
  rw [brief_chilled_eq a b hσ rfl,brief_chilled_eq a b hσ rfl,
    show -a.s = t from neg_neg _,show -b.s = u from neg_neg _]
  have h₄ : radiusTime u = b.S := by rw [hb];rfl
  have hp' : 0 < b.S/16 := warm_pos b.positive
  have he' := brief_drift_time (ht := hp') (congrArg (· / 16) h₄) h₃
  rw [h₄] at he'
  rw [briefFree,briefFree,sub_sub_sub_cancel_left]
  rw [Alarm.Thermal.free,Alarm.Thermal.free,sub_sub_sub_cancel_left] at he'
  exact he'


open Shot.Thermal Board
set_option maxHeartbeats 5600000
theorem brief_drift_return (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) {D η M₀ θ : ℝ} (hD : 0 < D) (hη : 0 < η)
    (hM₀ : 0 < M₀) (hθ : 0 < θ) :
    ∃ L κ γ α : ℝ, 0 < L ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      b.S ≤ σ*a.S →
      let cost := L*A^3/b.S^2
      let free := fun (y : UnitTorus) (z : ℕ → Ω) => returned a b z (shortNormal a hσ y)
      ∀ (y : UnitTorus) (z : ℕ → Ω),
      h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ cost
        (cost*Real.exp (-(γ*A^2))) (free y z) ∧
      ∀ {R : ℝ}, 0 ≤ R →
      ∀ z' : ℕ → Ω, h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      ‖a.G z (shortNormal a hσ y) - a.G z' (shortNormal a hσ y)‖ ≤ D*Real.exp (-(η*(R/Real.exp t)))/a.S →
      (∀ l ∈ Finset.Ico i j, ∀ u, dist u y ≤ R/10+Real.sqrt (s.grid.t (l+1)) →
        |h.mask l z u-h.mask l z' u| ≤ M₀*Real.exp (-(θ*(R/Real.exp t)))) →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ (cost*Real.exp (-(α*(R/Real.exp t))))
        (cost*Real.exp (-(γ*A^2))) (free y z - free y z') := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := lens_compact_pulse q hσ hσ'
  obtain ⟨G,ρ,hG,hρ,hg⟩ := brief_drift_chill q hσ hσ' hD hη
  obtain ⟨F,ε,hF,hε,hw⟩ := brief_chosen_legs q hσ hσ'
  let L := |q.setup.loss.K*q.setup.M|
  let κ := min ρ (min ε (δ/68))
  let γ := min (δ/4) (1/12800)
  let α := min θ (min (η/2) (δ/20))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : 34*κ ≤ δ/2 := by linarith only [show κ ≤ δ/68 from (min_le_right _ _).trans (min_le_right _ _)]
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ δ/4 := min_le_left _ _
  have hγ₀ : γ ≤ 1/12800 := min_le_right _ _
  have hα : 0 < α := by unfold α; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let M := 1+F+G+9*(ShellPrice δ L C + DriftPrice δ L C D M₀)
  have hc : 0 ≤ ShellPrice δ L C := by unfold ShellPrice; positivity
  have hd : 0 ≤ DriftPrice δ L C D M₀ := by unfold DriftPrice TwinPrice ShellPrice; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,κ,γ,α,hM,hk,hγ,hα,?_⟩
  intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs b a hb cost free y z hv
  have hp := b.positive
  have hba : b.S ≤ a.S := hb.trans (mul_le_of_le_one_left a.positive.le (hσ'.trans (by norm_num)))
  have hr := Real.exp_pos t
  have hR : Real.sqrt (s.grid.t j) ≤ Real.exp t := by
    have hu' := (s.grid.onArc hj ht).before
    change s.grid.t j ≤ time (-t) at hu'
    rw [time,neg_neg] at hu'
    exact Real.sqrt_le_iff.mpr ⟨hr.le,hu'⟩
  have leg (z : ℕ → Ω) (hV : h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j) :
      PatchLeg (warm_pos b.positive) y (Real.exp t) A (L*A/b.S) (a.b.V z-b.b.V z) := by
    have hh := h.exact_patch (warm_pos b.positive) hi hj hR hV (patch_price h (hi.trans hj) hu hj)
    rw [h.potential,h.potential] at hh
    exact hh
  have input := hf h hj ht hs hp hba
  have hw' := hw h (hi.trans hj) hj hu ht hs hb
  constructor
  · have hh := (leg z hv).total hr hs.1 hk.le (by linarith only [hk',hδ] : 34*κ ≤ δ)
      (input z y).2 ha (by linarith only [hγ',hδ] : γ ≤ δ/2) hγ₀
      (h:=0) (fun hh => (lt_irrefl _ hh).elim)
    rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,mul_assoc 9 (A^2),
      ShellPrice.scale] at hh
    change ShellBill _ _ _ _ _ _ (returned a b z (shortNormal a hσ y))
    rw [brief_returned_chilled]
    exact ShellBill.merge_base ha hF hc (show F+9*ShellPrice δ L C ≤ M by unfold M; linarith only [hG,hd])
      (Real.exp_pos _).le (trim_leg hr hs.1 (show κ ≤ ε from (min_le_right _ _).trans (min_le_left _ _)) le_rfl (hw'.1 y z)) hh
  intro R hR₀ z' hv' hinput hmarks
  have hg' := hg h (hi.trans hj) hj hu ht hs hR₀ (by linarith only [hb,mul_le_mul_of_nonneg_right hσ' a.positive.le,a.positive]) hinput
  have h₁ : ‖a.G z (shortNormal a hσ y) - a.G z' (shortNormal a hσ y)‖ ≤
      D/b.S*Real.exp (-(η*(R/Real.exp t))) := by
    refine hinput.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le hp hba) (Real.exp_pos _).le
  have h₃ : α ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : α ≤ δ/20 := (min_le_right _ _).trans (min_le_right _ _)
  have hrr : 0 ≤ R/Real.exp t := by positivity
  let Z := M₀*Real.exp (-(α*(R/Real.exp t)))
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h₅ : M₀*Real.exp (-(θ*(R/Real.exp t))) ≤ Z := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hrr))) hM₀.le
  obtain ⟨U,hU,hU'⟩ := h.earlier_patch_clip (R:=R/10) (warm_pos b.positive) hz hi hj hR hv hv'
    (fun l hl v hv => (hmarks l hl v hv).trans h₅)
  have hp₀ : Shot.price s i j ≤ L*A/b.S := patch_price h (hi.trans hj) hu hj
  have hh := (leg z hv).drift (leg z' hv') (hU.raise (mul_le_mul_of_nonneg_right hp₀ hz))
    hr hs.1 hk.le hk' (input z y).2 (input z' y).2 ha hγ' hγ₀ (div_nonneg hD.le hp.le) hrr hη.le h₃ h₄ hM₀.le hα.le h₁
    (by
      intro v hV
      rw [show R/Real.exp t/10*Real.exp t = R/10 by field_simp;ring] at hV
      have hh := hU' v hV
      rw [h.potential,h.potential,h.potential,h.potential] at hh
      exact hh)
  rw [mul_assoc 9 (A^2),DriftPrice.scale] at hh
  have he : Real.exp (-(η/2*(R/Real.exp t))) ≤ Real.exp (-(α*(R/Real.exp t))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₃ hrr))
  have hw₀ := trim_leg hr hs.1 (show κ ≤ ρ from min_le_left _ _)
    ((le_of_eq (show G*Real.exp (-(η/2*(R/Real.exp t)))/b.S^2 =
      G/b.S^2*Real.exp (-(η/2*(R/Real.exp t))) by ring)).trans
        (mul_le_mul_of_nonneg_left he (div_nonneg hG (sq_nonneg b.S)))) hg'
  change ShellBill _ _ _ _ _ _ (returned a b z (shortNormal a hσ y) - returned a b z' (shortNormal a hσ y))
  rw [brief_returned_chilled,brief_returned_chilled,sub_sub_sub_comm]
  exact ShellBill.merge ha hG hd (show G+9*DriftPrice δ L C D M₀ ≤ M by unfold M;linarith only [hc,hF])
    (Real.exp_pos _).le (Real.exp_pos _).le hw₀ hh



def EarlierDrift.briefColumns (g : EarlierDrift) {σ : ℝ} (hσ : 0 < σ) {i j : ℕ} (h : s.Room w)
    (hi : i ≤ j) (hj : j ≤ s.grid.k) {u t : ℝ}
    (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j)
    (R : ℝ) (y : UnitTorus) (z z' : ℕ → Ω) :=
  let b := h.contact (hi.trans hj) hu
  let a := h.contact hj ht
  let cost := g.L*A^3/b.S^2
  let err := cost*Real.exp (-(g.γ*A^2))
  let free := fun (z : ℕ → Ω) => returned a b z (shortNormal a hσ y)
  ShellBill (warm_pos b.positive) y (Real.exp t) g.κ cost err (free z) ∧
    ShellBill (warm_pos b.positive) y (Real.exp t) g.κ cost err (free z') ∧
    ShellBill (warm_pos b.positive) y (Real.exp t) g.κ
      (cost*Real.exp (-(g.α*(R/Real.exp t)))) err (free z-free z')

def EarlierDrift.briefTest (g : EarlierDrift) {σ : ℝ} (hσ : 0 < σ) (h : s.Room w) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (R : ℝ) (x : UnitTorus) (z z' : ℕ → Ω) :=
  ∀ {i : ℕ} (hi : i ≤ j) {u : ℝ} (hu : u ∈ s.grid.arc i),
    let b := h.contact (hi.trans hj) hu
    let a := h.contact hj ht
    b.S ≤ σ*a.S →
    ∀ y, dist x y ≤ R/240 →
    h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
    h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      g.briefColumns hσ h hi hj hu ht R y z z'


theorem brief_drift_inputs {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ (D : ℝ) (g : EarlierDrift), 1 ≤ D ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      ∀ᵐ p ∂twins W (testing U x), g.briefTest hσ h hj.le ht R x p.1 p.2 := by
  obtain ⟨D,C,η,hD,hC,hη,hf⟩ := brief_raw_inputs hσ hσ' W φ m B hp
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,hg⟩ := brief_drift_return q hσ hσ' hC hη hM (half_pos hθ)
  let g : EarlierDrift := ⟨L,κ,γ,α,hL,hκ,hγ,hα⟩
  refine ⟨max D 8,g,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [hf,hm,eventually_ge_atTop (2:ℝ)] with A hf hm hA s w h j hj t ht hs x R U hR hu
  have hr := Real.exp_pos t
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left D 8) hr.le).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right D 8) hr.le).trans hR
  have h₃ : 0 ≤ R := by linarith only [h₂,hr]
  filter_upwards [hf h hj ht hs h₁ hu,h.twin_region hj x hu] with p hf hh i hi u h₀ b a hb y hy hz hz'
  have ha := hg h hi hj.le h₀ ht hA hs hb y p.1 hz
  have hb' := hg h hi hj.le h₀ ht hA hs hb y p.2 hz'
  refine ⟨ha.1,hb'.1,ha.2 h₃ p.2 hz' ?_ ?_⟩
  · rw [norm_sub_rev]
    exact hf.2 y hy
  intro l hl
  exact (hm h hj).earlier_inner hj hM hθ hh ht h₂ hy l (Finset.mem_Ico.mp hl).2

#print axioms brief_drift_inputs
end Room
end Gauge
end Critical.Shield.Method.Vary
end