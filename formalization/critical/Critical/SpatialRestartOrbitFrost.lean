import Critical.TangentThermalDiscovery
import Critical.AnnulusPointBudget
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance orbitFrostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


theorem frost_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/512 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ {b : ℝ}, 0 < b → w^2 ≤ 2*b → ∀ x : UnitTorus,
      let f := ((b⁻¹:ℝ):ℂ) • physicalHeatVector ht x
      ‖f‖ ≤ C*w⁻¹^4 ∧ ‖p.step.R f‖ ≤ C*w⁻¹^2 ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/512) (1/512) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*(2*C)/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*C+2*C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p hp b hb hb' x f
  have h₁ : 1/512*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2/w^2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ hb,mul_comm b]
    exact hb'
  have hn : ‖f‖ ≤ 2*C*w⁻¹^4 := by
    unfold f
    rw [norm_smul]
    exact (mul_le_mul hb₀ (he.heat x) (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hd' := p.R_norm hd
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hD,div_pos (by positivity : 0 < 2*C) hd]) (by positivity)),
    (p.step.R.le_opNorm _).trans ((mul_le_mul hd' hn (norm_nonneg _) (by positivity)).trans ?_),?_⟩
  · rw [show w^2/δ*(2*C*w⁻¹^4) = 2*C/δ*w⁻¹^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) (by positivity)
  intro R hR
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm
    ((dist_self x).trans_le (mul_nonneg hm hw.le)) (he.heat x) (he.short x _ hm)
  have hx : ‖Decay.weight (shell x w κ (48*(R/48*w))) f‖ ≤
      (Real.exp (1+κ)+1)*(2*C*w⁻¹^4)*Real.exp (-(min κ γ*(R/48))) := by
    unfold f
    rw [map_smul,norm_smul]
    exact (mul_le_mul hb₀ hh (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  obtain ⟨u,h₃,h₄⟩ := (hl hw hu hπ hG p hp).domain hd hx
  rw [show 48*(R/48*w) = R*w by ring] at h₃
  refine ⟨u,h₃,h₄.trans ?_⟩
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  refine le_trans (b := D*w⁻¹^2*Real.exp (-(min κ γ/48*R))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (Real.exp_pos _).le)
  unfold D
  field_simp
  ring

end Critical.Shield.Alarm

namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance orbitFrostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance orbitFrostProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Board (LocalLeg)

def frostHeat (l b : ℝ) (x : UnitTorus) :=
  ((b⁻¹:ℝ):ℂ) • physicalHeatVector (show 0 < radiusTime l/512 by have := pos l; positivity) x

theorem frost_leg :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (_hG : matrixCube G (1/8)) {κ : ℝ},
      0 < κ → κ ≤ γ → ∀ {t : ℝ} (ht : 0 < t), t ≤ radiusTime l/2048 →
      ∀ {b : ℝ}, 0 < b → radiusTime l ≤ 2*b →
      ∀ x : UnitTorus, LocalLeg ht (frostHeat l b x) x (Real.exp l) κ
          (factor κ (16*γ)*B/radiusTime l^2) := by
  have ht : DiagonalTail (1/1024) (1/512) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,h⟩ := ht.sources (by norm_num)
  refine ⟨2*C,γ/16,by positivity,by positivity,?_⟩
  intro l hs G hG κ hκ hk t ht h₁ b hb hb' x
  have hp := pos l
  let T := radiusTime l/512-t
  have hd : 0 < T := by unfold T; linarith
  have ht' : radiusTime l ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have hh : radiusTime l = Real.exp l^2 := rfl
  have hv := h (Real.exp_pos _) hs.1 hs.2 hd (by unfold T; linarith only [h₁,hh,hp])
    (by unfold T; linarith only [ht,hh]) (by unfold T; linarith only [ht,ht']) hG
  have hy : Profile (physicalHeatVector hd x) x (Real.exp l) (C*(Real.exp l)⁻¹^2) γ :=
    ⟨hv.heat x,hv.short x⟩
  refine ⟨((b⁻¹:ℝ):ℂ) • physicalHeatVector hd x,?_,?_⟩
  · have hf : 0 < factor κ γ := factor_pos (by linarith only [hk,hγ])
    have hv := hy.weighted (Real.exp_pos _) hs.1 hκ.le (by linarith only [hk,hγ])
    have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2/radiusTime l := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ hp,
        inv_mul_le_iff₀ hb,mul_comm b]
      exact hb'
    rw [map_smul,norm_smul,show 16*(γ/16)=γ by ring]
    exact (mul_le_mul hb₀ hv (norm_nonneg _) (by positivity)).trans_eq (by
      rw [hh]; field_simp; ring)
  rw [map_smul,physicalHeatVector_add ht hd, frostHeat]
  congr 2
  unfold T
  ring

def frostFree (a : RealAxis.HeatSymbol) (l s b : ℝ) (x : UnitTorus) (u : UnitTorusL2) :=
  frostHeat l b x - (Screen.corr a (radiusTime l) - Screen.corr a (radiusTime s)) u

theorem frost_free_leg (hc : 0 ≤ C) (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l s : ℝ}, Slender l → 128*radiusTime s ≤ radiusTime l →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {b : ℝ}, 0 < b → radiusTime l ≤ 2*b → ∀ {x : UnitTorus} {u : UnitTorusL2},
    Profile u x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := pos s; positivity)
        (frostFree (matrixHeat G hG) l s b x u) x (Real.exp l) κ (B/radiusTime s^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := frost_leg
  obtain ⟨A,δ,hA,hδ,ha⟩ := heat_leg hη
  let k := min γ δ
  have hk : 0 < k := lt_min hγ hδ
  have h₁ : k ≤ γ := min_le_left _ _
  have h₂ : k ≤ δ := min_le_right _ _
  let M := factor k (16*γ)*D
  let T := factor k (16*δ)*A*C
  have hm : 0 ≤ M := mul_nonneg (factor_pos (by linarith only [hγ,h₁])).le hD
  have ht : 0 ≤ T := mul_nonneg (mul_nonneg (factor_pos
    (by linarith only [hδ,h₂])).le hA) hc
  refine ⟨M+(T+T),k,by positivity,hk,?_⟩
  intro l s hs hsl G hG b hb hd x u hu
  have hv := pos s
  have hy : radiusTime s ≤ radiusTime l := by linarith only [hsl,hv]
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hh := h hs hG hk h₁ hp (by linarith only [hsl]) hb hd x
  have hh₁ := ha hs hG hk h₂ hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hk h₂ hp le_rfl hw hs.1 hu
  rw [frostFree,ContinuousLinearMap.sub_apply]
  refine leg_le (leg_sub hh (leg_sub hh₁ hh₂)) ?_
  have hi {b : ℝ} : factor k (16*δ)*(A*Real.exp l^2*(C/radiusTime l)/b^2) = T/b^2 := by
    have := pos l
    change factor k (16*δ)*(A*radiusTime l*(C/radiusTime l)/b^2) = _
    rw [show A*radiusTime l*(C/radiusTime l) = A*C by field_simp; ring]
    unfold T
    ring
  rw [hi,hi,add_div,add_div]
  exact add_le_add (div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ hv.le hy 2))
    (add_le_add (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hv.le hy 2)) le_rfl)

end Critical.Shield.Alarm.Thermal

namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotFrostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)

def frostPulse (x : UnitTorus) :=
  ((a.base⁻¹:ℝ):ℂ) • physicalHeatVector (show 0 < a.S/512 by have := a.positive; positivity) x

def frostExit (x : UnitTorus) (z : Z) :=
  frostPulse a x - (a.a.L a.s - b.a.L b.s) (a.G z (frostPulse a x))

theorem frostExit_eq (ha : b.a = a.a) (x : UnitTorus) (z : Z) :
    frostExit a b x z = Alarm.Thermal.frostFree a.a (-a.s) (-b.s) a.base x (a.G z (frostPulse a x)) := by
  have he : frostPulse a x = Alarm.Thermal.frostHeat (-a.s) a.base x := rfl
  rw [frostExit,←a.corr_eq,←b.corr_eq,ha,Alarm.Thermal.frostFree,← he]
  rfl

theorem frostExit_price {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y δ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → 128*b.S ≤ a.S →
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, Board.LocalLeg (warm_pos b.positive)
        (frostExit a b x z) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.frost_shell hd hB
  obtain ⟨C,κ,hC,hκ,hf⟩ := Alarm.Thermal.frost_free_leg hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs ht z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have hu : a.S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht' := Tangent.Reading.base_lower a hu
  have h₀ := h (Real.exp_pos _) hs.1 hs.2 (show 0 < a.S/512 by have := a.positive; positivity) rfl hG p hp a.base_pos ht' x
  have hr : Alarm.Thermal.Profile (a.G z (frostPulse a x)) x (Real.exp (-a.s)) (D/a.S) γ := by
    rw [show D/a.S = D*(Real.exp (-a.s))⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp (-a.s)) from hu) hu'
  rw [frostExit_eq a b hb,ha]
  exact hf (s:=-b.s) hs ht hG a.base_pos ht' hr

theorem returned_frostExit (x : UnitTorus) (z : Z) :
    returned a b z (frostPulse a x) = frostExit a b x z -
      (a.b.V z - b.b.V z) (a.G z (frostPulse a x)) := by
  rw [returned,increment,ContinuousLinearMap.add_apply,frostExit]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
