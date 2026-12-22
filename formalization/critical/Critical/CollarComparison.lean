import Critical.CollarAssemble
import Critical.CollarFee

/-! §§5–6. The averaged jump is controlled by the exact refreshed
low-mode weight, with half the layer time as the squared radius.
Every condition on the operators is imposed at the anchor. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z]

def price (C K h n g δ : ℝ) :=
  let H := LocalAverage.budget δ⁻¹ h n g (n^24)
  (2*K*Real.sqrt (1+C)+2)^2 * cost C H H * (1+(2/(5*δ))^2)

theorem comparison (D δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {g h C K : ℝ}, (w^2)⁻¹ ≤ Real.exp (5*n) →
      0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 → 0 ≤ C → 0 ≤ K →
      ∀ (b b' c : Sample Z) (ω : Z) (m : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (D*n*w) →
        Screen.Lower m (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (LocalAverage.ref b ω m (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        Screen.Lower m (Screen.form (b'.A ω)) (w^2) δ →
        Decay.Error (LocalAverage.ref b' ω m (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        Screen.Lower m (Screen.form (c.A ω)) (w^2) δ →
        ∀ r : Geometry (c.A ω) P (w^2) C K, r.Same (b.A ω) → r.Same (b'.A ω) →
        ∀ E, (∀ u, ‖P u‖^2 ≤ TraceOverlap.mass E u) →
        ∀ t : ℝ, t/2 = w^2 →
        h⁻¹*(∫ x in Set.Ioc (0:ℝ) h, ‖jump b b' ω P g (w^2) 1 x‖) ≤
          Seed.weight E (price C K h n g δ/w^2) δ t c ω := by
  filter_upwards [averaged (Z := Z) D δ κ hd hk] with n hn
  intro w hw hu g h C K hb hg hg₁ hh hh₁ he hc hK b b' c ω m P z hp gb eb gb' eb' gc
    r hr hr' E hE t ht
  have hw' := sq_pos_of_pos ((Real.exp_pos _).trans_le hw)
  have ht' : 0 < t := by linarith only [ht,hw']
  let U := fee c ω δ t E
  have hU : w^2 ≤ U := ht.ge.trans (fee_lower c ω δ ht' E)
  have hsign := two_signs c ω hd ht' hp.norm hE
  have hscale : 0 ≤ charge C K U := by
    have := hw'.trans_le hU
    unfold charge
    positivity
  refine (hn w hw hu zero_lt_one (by simpa only [inv_one,mul_one] using hb) hg hg₁ hh hh₁ he hc hscale b b' ω m hp
    gb eb gb' eb' ?_).trans_eq ?_
  · intro x hx
    exact transition b b' c ω r hr hr' hw' hc hK hp.norm hU zero_lt_one hg hg₁
      ⟨hx.1,hx.2.trans hh₁⟩ (boost_pos c ω m hw' hd.le gc) hsign.1 hsign.2
  · rw [charge,mul_pow,show U^2 = _ from fee_sq c ω δ t E]
    unfold Seed.weight price
    ring

end Critical.Collar
