import Critical.CollarMean
import Critical.CollarShift

/-! Local mean of a single inverse jump in physical units. The same
spatial test and the same two anchored operators are used for every x. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

structure Transition (A B A' B' : Readout.Hamiltonian) (P : UnitTorusOperator)
    (t C L : ℝ) where
  d : Zone A P t C
  e : Zone B P t C
  d' : Zone A' P t C
  e' : Zone B' P t C
  cuts : d.cut = e.cut
  cuts' : d'.cut = e'.cut
  right : Sources e e' A A' L
  left : Sources d d' B B' L

variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)
  (P : UnitTorusOperator) {a σ g : ℝ}

def jump (g t σ x : ℝ) :=
  LocalAverage.inverse c ω P (g/t) σ x - LocalAverage.inverse b ω P (g/t) σ x

abbrev Data (g t σ C L x : ℝ) :=
  Transition (pencil b ω P (g/t) σ x) (pencil b ω P (g/t) (-σ) x)
    (pencil c ω P (g/t) σ x) (pencil c ω P (g/t) (-σ) x) P t C L

theorem single (ht : 0 < t) (hg : 0 < g) (hs : 0 < σ)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (x : ℝ) (d : Data b c ω P g t σ C L x) :
    ‖jump b c ω P g t σ x‖ ≤ L^2*
      cost C ‖LocalAverage.test c ω P g t σ x‖ ‖LocalAverage.test b ω P g t σ x‖/t :=
  op d.d d.e d.d' d.e' ht hc hl (signs b ω P _ σ x) (signs c ω P _ σ x)
    (LocalAverage.spec b ω P (div_pos hg ht) hs (Complex.ofReal_im x).ge).1
    (mirror b ω P x (div_pos hg ht) hs)
    (LocalAverage.spec c ω P (div_pos hg ht) hs (Complex.ofReal_im x).ge).1
    (mirror c ω P x (div_pos hg ht) hs)
    d.cuts d.cuts' d.right d.left

theorem continuous_jump (ht : 0 < t) (hg : 0 < g) (hs : 0 < σ) :
    Continuous (jump b c ω P g t σ) := by
  have hc (d : Sample Z) : Continuous (fun x : ℝ => LocalAverage.inverse d ω P (g/t) σ x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (LocalAverage.analytic d ω P _ (div_pos hg ht) hs (Complex.ofReal_im x).ge).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
  exact (hc c).sub (hc b)

theorem averaged (D δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {σ g h C L : ℝ}, 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 → 0 ≤ C → 0 ≤ L →
      ∀ (b c : Sample Z) (ω : Z) (m : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (D*n*w) →
        Screen.Lower m (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (LocalAverage.ref b ω m (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        Screen.Lower m (Screen.form (c.A ω)) (w^2) δ →
        Decay.Error (LocalAverage.ref c ω m (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        (∀ x ∈ Set.Icc (0:ℝ) h, Nonempty (Data b c ω P g (w^2) σ C L x)) →
        let H := LocalAverage.budget δ⁻¹ h n g (n^24)
        h⁻¹*(∫ x in Set.Ioc (0:ℝ) h, ‖jump b c ω P g (w^2) σ x‖) ≤
          L^2 * cost C H H / w^2 := by
  filter_upwards [local_average (Ω := Z) D δ κ hd hk] with n hn
  intro w hw hu σ g h C L hs hb hg hg₁ hh hh₁ he hc hl b c ω m P z hp gb eb gc ec hdata H
  have ht := sq_pos_of_pos ((Real.exp_pos _).trans_le hw)
  exact mean ht hh (continuous_jump b c ω P ht hg hs).norm
    (test_continuous c ω P hg ht hs).norm (test_continuous b ω P hg ht hs).norm
    (hn w hw hu hs hb hg hg₁ hh hh₁ he c ω m hp gc ec)
    (hn w hw hu hs hb hg hg₁ hh hh₁ he b ω m hp gb eb)
    (fun x hx => single b c ω P ht hg hs hc hl x (hdata x hx).some)

end Critical.Collar
