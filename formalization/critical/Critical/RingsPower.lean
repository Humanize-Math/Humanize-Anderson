import Critical.RingsSqueeze
import Critical.AlarmCorrectionTests
import Critical.AlarmResponseLimit

/-! The local mass bound for the full inverse, uniform over the source
and the locations of the centers. No assumption on fourth moments enters. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsPowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {δ K R d : ℝ} {j : ℕ}

private theorem forcing (hd : 0 < δ) (p : Alarm.Stage a A t δ)
    (f : UnitTorusL2) (hf : ‖f‖ ≤ 1) :
    let u : UnitTorusDomain := ⟨p.R f,p.eqn.inDomain f⟩
    ‖(u:UnitTorusL2)‖ ≤ t/δ ∧ ‖A u‖ ≤ 1 + δ⁻¹ := by
  intro u
  have ht := p.pos
  have hu : ‖(u:UnitTorusL2)‖ ≤ t/δ := (p.R.le_opNorm f).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hf).trans (p.inverse_bound hd))
  refine ⟨hu,?_⟩
  have he : A u + Screen.corr a t (u:UnitTorusL2) = f := p.eqn.apply_inverse _
  rw [eq_sub_of_add_eq he]
  refine (norm_sub_le _ _).trans (add_le_add hf
    (((Screen.corr a t).le_opNorm _).trans ?_))
  exact (mul_le_mul (Alarm.TestingScale.corr_size a ht) hu (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp)

private theorem paid (B : ℝ) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ n : ℝ in atTop, ∀ {j : ℕ}, (j:ℝ) ≤ C*n → (j:ℝ)*loss B M n ≤ d/4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((C*32768*(fee B M + 2*M)/(d/4))^2)] with n hn he
  intro j hj
  have hp := zero_lt_one.trans_le hn
  have hi := (div_le_iff₀ (show 0 < d/4 by positivity)).mp (Real.le_sqrt_of_sq_le he)
  refine (mul_le_mul_of_nonneg_right hj (loss_nn hM hp.le)).trans ?_
  rw [loss,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hi hp.le).trans_eq (by ring))

private theorem scalar {x y : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 1 ≤ n) (hj : (j:ℝ) ≤ C*n) (ht : 0 < t)
    (hδ : 0 < δ) (hr : R^2 ≤ t) (hx : 0 ≤ x) (h₁ : x ≤ t/δ) (hy : 0 ≤ y)
    (h₂ : y ≤ 1+δ⁻¹) :
    let P := D*K + (δ+1+C*far M)*K/(d/4)
    D*K*x^2 ≤ P*n*(t/δ)^2 ∧
    R^2*K*y*x + j*far M*K*x^2 ≤ d/4*(P*n*(t/δ)^2) := by
  intro P
  have hm : 0 ≤ far M := by unfold far; positivity
  have hp : D*K ≤ P := le_add_of_nonneg_right (by positivity)
  have hh : (δ+1+C*far M)*K ≤ d/4*P := by
    rw [mul_comm (d/4),← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have h₀ := zero_lt_one.trans_le hn
  refine ⟨mul_le_mul (hp.trans (le_mul_of_one_le_right (le_trans (by positivity) hp) hn))
    (pow_le_pow_left₀ hx h₁ _) (sq_nonneg _)
      (mul_nonneg (le_trans (by positivity) hp) h₀.le),?_⟩
  calc
    _ ≤ t*K*(1+δ⁻¹)*(t/δ) + C*n*far M*K*(t/δ)^2 := by gcongr
    _ = (δ+1+C*far M*n)*K*(t/δ)^2 := by field_simp; ring
    _ ≤ (δ+1+C*far M)*n*K*(t/δ)^2 := by
      gcongr
      linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ δ+1)]
    _ = (δ+1+C*far M)*K*n*(t/δ)^2 := by ring
    _ ≤ d/4*P*n*(t/δ)^2 := by gcongr
    _ = _ := by ring

def Power (M C K δ P α n : ℝ) : Prop :=
  ∀ {t s R : ℝ} {j : ℕ} {a : RealAxis.HeatSymbol} {A : Hamiltonian},
    (j:ℝ) ≤ C*n → t ≤ 1 → 0 < s → s ≤ R → R ≤ Real.sqrt t →
    Layered A M n j → (∀ {τ : ℝ}, 0 < τ → τ ≤ t → Screen.Lower a (Screen.form A) τ δ) →
    ∀ (v : Alarm.Stage a A t δ) (p : Patch R K) (f : UnitTorusL2), ‖f‖ ≤ 1 →
      p.total (v.R f) s ≤ P*n*(t/δ)^2*(s/R)^α

theorem power (hM : 0 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ α P : ℝ, 0 < α ∧ 0 ≤ P ∧ ∀ᶠ n : ℝ in atTop, Power M C K δ P α n := by
  obtain ⟨d,D,hd,hD,hgap⟩ := tight hδ
  obtain ⟨B,hB,hb⟩ := gates
  obtain ⟨α,hα,hα',hα''⟩ := choose_exponent B hd
  let P := D*K + (δ+1+C*far M)*K/(d/4)
  have hD₀ : 0 ≤ D := by linarith only [hD]
  refine ⟨α,P,hα,by unfold P far; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),paid (C:=C) B hM hd] with n hn hcost
  intro t s R j a A hj ht hs hR hr h hpre v p f hf
  let u : UnitTorusDomain := ⟨v.R f,v.eqn.inDomain f⟩
  have hw : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have he : Tight A (Real.sqrt t) d D := hgap (A:=A) (a:=a) hw (fun ht' hu => hpre ht'
    (hu.trans_eq (Real.sq_sqrt v.pos.le)))
  obtain ⟨h₁,h₂⟩ := forcing hδ v f hf
  have hr' : R^2 ≤ t := (pow_le_pow_left₀ (hs.trans_le hR).le hr 2).trans_eq (Real.sq_sqrt v.pos.le)
  obtain ⟨h₃,h₄⟩ := scalar hd hK hM hC hD₀ hn hj v.pos hδ hr' (norm_nonneg _) h₁ (norm_nonneg _) h₂
  exact h.decay p u hb (hr.trans hw) hr hM hn hK hd hD he hα' hα'' (hcost hj) h₃ h₄ hs hR

end Critical.Shield.Rings
