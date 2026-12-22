import Critical.TangentSlotNearDomain
import Critical.TangentThermalFront
import Critical.AnnulusFreeZone
import Critical.TangentThermalDecay
import Critical.AlarmWaves
import Critical.AlarmDiagonalTail


noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance rareFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


theorem window_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/16 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ x : UnitTorus,
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht x
      ‖f‖ ≤ C*w⁻¹^4 ∧ ‖p.step.R f‖ ≤ C*w⁻¹^2 ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*C/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C+C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p hp x f
  have h₁ : 1/16*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := (hc hw hu hπ ht h₁.le h₁.ge h₂ hG)
  have hn := he.base x
  have hd' := p.R_norm hd
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right (by linarith only [hD,div_pos hC hd]) (by positivity)),
    (p.step.R.le_opNorm _).trans ((mul_le_mul hd' hn (norm_nonneg _) (by positivity)).trans ?_),?_⟩
  · rw [show w^2/δ*(C*w⁻¹^4) = C/δ*w⁻¹^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) (by positivity)
  intro R hR
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm
    ((dist_self x).trans_le (mul_nonneg hm hw.le)) hn (he.baseClose x _ hm)
  obtain ⟨u,h₃,h₄⟩ := (hl hw hu hπ hG p hp).domain hd hh
  rw [show 48*(R/48*w) = R*w by ring] at h₃
  refine ⟨u,h₃,h₄.trans ?_⟩
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  refine le_trans (b := D*w⁻¹^2*Real.exp (-(min κ γ/48*R))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (Real.exp_pos _).le)
  unfold D
  field_simp
  ring

theorem twin_window_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/16 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        p.U (u:UnitTorusL2) = q.U (u:UnitTorusL2)) →
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  refine ⟨4*(Real.exp (1+κ)+1)*C/δ,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq x y R hR hx hsame f
  have h₁ : 1/16*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.base y) (he.baseClose y _ hm)
  rw [show 48*(R/48*w) = R*w by ring] at hh
  refine ((hl hw hu hπ hG p hp).twin (hl hw hu hπ hG q hq) hd hh hsame).trans_eq ?_
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  field_simp
  ring


end Critical.Shield.Alarm

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcSourceWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "PT" => UnitTorus × UnitTorus
open Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r t κ C D L : ℝ} (a : Contact Y β)
    {Q : KineticMatrix}
open Shot

def windowSource (x : UnitTorus) : UV :=
  a.a.screened a.s a.a.D (physicalHeatDomain (warm_pos a.positive) x)

theorem window_source_eq {hQ : matrixCube Q (1/8)} (he : a.a = matrixHeat Q hQ)
    (hs : a.S = r^2) {ht : 0 < t} (ht' : t = a.S/16) (x : UnitTorus) :
    windowSource a x = Critical.Shield.Alarm.principal (matrixHeat Q hQ) (matrixKinetic Q hQ)
      r ht x := by
  subst t
  have hc : Screen.corr a.a a.S = a.a.L a.s := by
    rw [Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [windowSource,RealAxis.HeatSymbol.screened_apply,Critical.Shield.Alarm.principal,
    Critical.Shield.Alarm.diagonal,matrixKinetic_eq_heat,← he,← hs,hc]

theorem window_inverse (x : UnitTorus) :
    a.a.shortGreen a.s (windowSource a x) = physicalHeatVector (warm_pos a.positive) x :=
  a.frozen_free.inverse_apply _

theorem window_value (z : Y) (p : PT) :
    physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z) p =
      ⟪windowSource a p.1,(a.G z-a.a.shortGreen a.s) (windowSource a p.2)⟫_ℂ := by
  have he : a.G z - a.a.shortGreen a.s = a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  rw [he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← a.a.sym_short,window_inverse,window_inverse]
  rfl

theorem window_price {B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (b : Contact Y β) {G : KineticMatrix} (hG : matrixCube G (1/8)), b.a = matrixHeat G hG →
      Alarm.Thermal.Slender (-b.s) → ∀ (z : Y), Decay.Prepared (b.b.V z) (Real.exp (-b.s)) B →
      ∀ p : PT, let w := Real.exp (-b.s)
      ‖physicalHeatSmoothedKernel (warm_pos b.positive) (b.field z) p‖ ≤
        C/w^6*Real.exp (-γ*(dist p.1 p.2/w)) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := window_shell hd hB
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨D,δ,hD,hδ,hf⟩ := ht.sources (by norm_num)
  let η := min δ γ/3
  have hη : 0 < η := by unfold η; positivity
  refine ⟨2*D*(C+D),η,by positivity,hη,?_⟩
  intro Y _ b G hG ha hs z hz p w
  have hw : 0 < w := Real.exp_pos _
  have hb : b.S = w^2 := rfl
  have hs₀ := warm_pos b.positive
  let v := b.medium hG z ha hb
  have h₀ := h hw hs.1 hs.2 hs₀ (by rw [hb]) hG v hz p.2
  have h₁ := hf hw hs.1 hs.2 hs₀ (by rw [hb]; linarith) (by rw [hb]; linarith)
    (by linarith only [hb,pow_le_one₀ hw.le hs.1 (n:=2)]) hG
  have h₂ : Thermal.Profile (windowSource b p.1) p.1 w (D*w⁻¹^4) δ := by
    rw [window_source_eq b (hQ := hG) ha hb (ht:=hs₀) rfl]
    exact ⟨h₁.base p.1,h₁.baseClose p.1⟩
  have h₃ : Thermal.Profile (physicalHeatVector hs₀ p.2) p.2 w (D*w⁻¹^2) δ :=
    ⟨h₁.heat p.2,h₁.short p.2⟩
  have h₄ : Thermal.Profile (b.G z (windowSource b p.2)) p.2 w (C*w⁻¹^2) γ := by
    rw [window_source_eq b (hQ := hG) ha hb (ht:=hs₀) rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) p.2 (R*w) from hu) hu'
  rw [window_value,ContinuousLinearMap.sub_apply,inner_sub_right,window_inverse]
  have h₅ := h₂.pair h₃ hw le_rfl
  rw [min_self] at h₅
  have h₆ : Real.exp (-(δ/3)*(dist p.1 p.2/w)) ≤ Real.exp (-η*(dist p.1 p.2/w)) := by
    have hh := min_le_left δ γ
    unfold η
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add (h₂.pair h₄ hw le_rfl)
    (h₅.trans (mul_le_mul_of_nonneg_left h₆ (by positivity)))).trans_eq ?_)
  rw [←add_mul]
  congr 1
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board
