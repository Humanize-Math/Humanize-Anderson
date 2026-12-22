import Critical.RingsShape
import Critical.AlarmMorreyPast

/-! A prefix is coercive on every ball well below its top radius.
This combines monotonicity of the inserted forms with the local gap
on periodic gauge cubes. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {δ d : ℝ}

def Tight (A : Hamiltonian) (w d D : ℝ) : Prop :=
  ∀ {s : ℝ}, 0 < s → D*s ≤ w → ∀ {B : ℝ} {z : UnitTorus} (b : Gate z s B)
    (u : UnitTorusDomain), d * mass z s u ≤
      s^2*(⟪A (b.p.cut u),(b.p.cut u:UnitTorusL2)⟫_ℂ).re

private theorem contain (hs : 0 < s) : Metric.closedBall z (128*s) ⊆
    unitGaugeCube z (256*s) 4 := by
  intro x hx j
  refine le_trans (closedBall_subset_unitGaugeCube z (by positivity : 0 < 256*s)
    (by positivity) hx j) ?_
  rw [div_le_iff₀ (by positivity : 0 < (256*s)^2)]
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2) (sq_nonneg (128*s))
  exact he.trans_eq (by ring)

theorem tight (hδ : 0 < δ) :
    ∃ d D : ℝ, 0 < d ∧ 32768 ≤ D ∧ ∀ {A : Hamiltonian} {a : RealAxis.HeatSymbol} {w : ℝ},
      w ≤ 1 → (∀ {t : ℝ}, 0 < t → t ≤ w^2 → Screen.Lower a (Screen.form A) t δ) →
      Tight A w d D := by
  obtain ⟨R,c,hR,hc,h⟩ := Alarm.Morrey.local_gap (half_pos hδ)
  refine ⟨c/256^2,32768+2048*R,by positivity,by linarith only [hR],?_⟩
  intro A a w hw hp s hs hd B z b u
  have hm : 8*(R*(256*s)) ≤ w := by linarith only [hd,hs]
  have hπ : 2*Real.pi*(R*(256*s)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)
      (by positivity)).trans (hm.trans hw)
  have ht : 2*(R*(256*s))^2 ≤ w^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
    rw [mul_pow (8:ℝ)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hl := hp (by positivity) ht
  rw [show δ = 2*(δ/2) by ring] at hl
  have he := h (by positivity : 0 < 256*s) (by linarith only [hm,hw]) hπ hl z (b.p.cut u)
    (by
      filter_upwards [b.p.ae u] with x hx h'
      have hi : 128*s < dist x z := lt_of_not_ge
        (fun h'' => h' (contain hs (Metric.mem_closedBall.mpr h'')))
      rw [hx,(b.outside x hi).1,Complex.ofReal_zero,zero_mul])
  rw [← inner_conj_symm,Complex.conj_re] at he
  refine (mul_le_mul_of_nonneg_left (b.lower u) (by positivity : 0 ≤ c/256^2)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Rings
