import Critical.RingsHole
import Critical.RingsSparse

/-! A common polynomial window works for both kinds of local tests.
The exponents depend only on the gap and the fixed screening parameters. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsRayPowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {δ K R d β N : ℝ} {j J p : ℕ}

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

def RayPower (M C K δ P α n : ℝ) : Prop :=
  ∀ {t s R : ℝ} {j : ℕ} {a : RealAxis.HeatSymbol} {A : Hamiltonian},
    (j:ℝ) ≤ C*n → t ≤ 1 → 0 < s → s ≤ R → R ≤ Real.sqrt t →
    Layered A M n j → (∀ {τ : ℝ}, 0 < τ → τ ≤ t → Screen.Lower a (Screen.form A) τ δ) →
    ∀ (_v : Alarm.Stage a A t δ) (p : Patch R K) {u : UnitTorusDomain} {ε : ℝ} {S : Set UnitTorus},
      Low a A t δ ε S u → (p.I.card:ℝ)*ε ≤ 1 →
      p.total u s ≤ P*n*‖(u:UnitTorusL2)‖^2*(s/R)^α

theorem ray_power (hM : 0 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ α P : ℝ, 0 < α ∧ 0 ≤ P ∧ ∀ᶠ n : ℝ in atTop, RayPower M C K δ P α n := by
  obtain ⟨d,D,hd,hD,hgap⟩ := tight hδ
  obtain ⟨B,hB,hb⟩ := pairs
  obtain ⟨α,hα,hα',hα''⟩ := choose_exponent (2*B) hd
  let L := 6*δ*K+1+4*K
  let P := D*K + (L+2*C*far M*K)/(d/4)
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have h₀ : 0 ≤ L := by unfold L; positivity
  have hm : 0 ≤ far M := by unfold far; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨α,P,hα,hP,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),paid (C:=C) B hM (half_pos hd)] with n hn hcost
  intro t s R j a A hj ht hs hR hr h hpre v p u ε S hu he
  have hw : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have hg : Tight A (Real.sqrt t) d D := hgap (A:=A) (a:=a) hw (fun ht' hu' => hpre ht'
    (hu'.trans_eq (Real.sq_sqrt v.pos.le)))
  have h₃ : D*K ≤ P*n := (show D*K ≤ P from le_add_of_nonneg_right
    (by positivity)).trans (le_mul_of_one_le_right hP hn)
  have h₄ : L+2*j*far M*K ≤ d/4*(P*n) := by
    have hh : L+2*C*far M*K ≤ d/4*P := by
      rw [mul_comm (d/4),← div_le_iff₀ (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    have hc := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hn)
    rw [← mul_assoc]
    refine le_trans ?_ hc
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right h₀ hn)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)) hm) hK).trans_eq (by ring))
  apply h.decay_low p u hb v hu hδ he (hr.trans hw) hr hM hn hK hd hD hg hα'
  · linarith only [hα'',hd]
  · linarith only [hcost hj]
  · exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  · rw [← mul_assoc (d/4)]
    exact mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
  · exact hs
  exact hR

def Wide (g : Setup β) (J p : ℕ) (K N : ℝ) : Prop :=
  Width g J p K N ∧ ∃ α P : ℝ, 0 < α ∧ 0 ≤ P ∧ 8*P ≤ N ∧
    (Method.Ladder.power (2*J):ℝ)+2 ≤ p*α ∧ 2 ≤ N ∧
    ∀ x : ℝ, N ≤ x → RayPower g.M (2*|g.loss.K|) (2*K) (10*g.δ) P α ⌊x⌋₊

theorem wide (g : Setup β) (J : ℕ) (hK : 0 ≤ K) :
    ∃ p : ℕ, ∀ᶠ N in atTop, Wide g J p K N := by
  obtain ⟨α,P,hα,hP,h⟩ := ray_power g.nonneg (by positivity : 0 ≤ 2*|g.loss.K|)
    (by positivity : 0 ≤ 2*K) (mul_pos (by norm_num : (0:ℝ) < 10) g.pos)
  obtain ⟨p,hp⟩ := enough J hα
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  obtain ⟨p',hp'⟩ := widths g J hK
  refine ⟨p+p',?_⟩
  filter_upwards [eventually_ge_atTop (8*P),hp',eventually_ge_atTop (T+1)] with N hu hv hw
  obtain ⟨α',P',h₀,h₁,h₂,h₃,hv',h₄⟩ := hv
  refine ⟨⟨α',P',h₀,h₁,h₂,h₃.trans ?_,hv',h₄⟩,α,P,hα,hP,hu,hp.trans ?_,hv',
    fun x hx => hT _ (by linarith only [hw,hx,Nat.lt_floor_add_one x])⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) h₀.le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hα.le

end Critical.Shield.Rings
