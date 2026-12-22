import Critical.NodeSupport
import Critical.CollarRanges

/-! A common threshold for the local averages at every scalar
damping above one. The unit sample space eliminates the dependence
of the threshold on the length of the tape. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

def allowance (δ h n g : ℝ) :=
  LocalAverage.budget δ⁻¹ h n g (n^24)

def Bounds (M D δ n : ℝ) : Prop :=
  ∀ {w r R g h σ : ℝ} {a : ℕ} {z : UnitTorus} {E : Set UnitTorus},
      Ranges M n w r R z E → Rate a n δ h g → 1 ≤ σ →
      ∀ {P : UnitTorusOperator}, Plateau P (Profile.radius z r) E →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z),
      Ready hG b ω w D δ →
      (∫ u in Set.Ioc (0:ℝ) h, ‖LocalAverage.test b ω P g (w^2) σ u‖) ≤
        h*allowance δ h n g

theorem bounds (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, Bounds M D δ n := by
  obtain ⟨κ,hκ,hk⟩ := Decay.uniform hd hD
  filter_upwards [local_average (Ω := Unit) M δ κ hd hκ] with n hn
  intro w r R g h σ a z E hw hr hs P p G hG Z _ b ω ha
  have hw' := (Real.exp_pos _).trans_le hw.lower
  have ht := sq_pos_of_pos hw'
  have hs' := zero_lt_one.trans_le hs
  have hb : (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) :=
    (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hs)).trans hw.floor
  have hp := pinned b ω ha
  have hx := hn w hw.lower hw.upper hs' hb hr.first hr.last hr.pos hr.unit hr.band
    (pin b ω) () Screen.iso (p.restricts hw.outer) hp.gap
    (hk hw' hw.upper hw.period (pin b ω) () hG hp.kinetic hp.bounded z)
  have he : LocalAverage.test (pin b ω) () P g (w^2) σ =
      LocalAverage.test b ω P g (w^2) σ := by
    funext u
    have hh := (spec (pin b ω) () P (div_pos hr.first ht) hs' (Complex.ofReal_im u).ge).1
    have he := (spec b ω P (div_pos hr.first ht) hs' (Complex.ofReal_im u).ge).1
    rw [test,test,Q,Q,hh.unique he]
  rw [he,integral_Icc_eq_integral_Ioc,inv_mul_le_iff₀ hr.pos] at hx
  exact hx

end Critical.Collar.Node
