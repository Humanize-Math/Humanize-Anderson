import Critical.CollarAnnulus

/-! Uniform comparison theorem at an unshifted, partially inserted
anchor. The conjugation budget is for the bounded perturbation only. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {Z : Type} [MeasurableSpace Z]

structure Ready {G : KineticMatrix} (hG : matrixCube G (1/8))
    (b : Sample Z) (ω : Z) (w D δ : ℝ) : Prop where
  kinetic : b.ref.D = (matrixKinetic G hG).D
  bounded : Decay.Prepared (b.V ω) w D
  gap : Screen.Lower Screen.iso (Screen.form (b.A ω)) (w^2) δ

def allowanceAt (D h n g δ : ℝ) :=
  price (loss D+3) (Real.sqrt (1+2*loss D)) h n g δ

theorem prepared (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℝ in atTop, ∀ w : ℝ,
      Real.exp (-3*n) ≤ w → w ≤ 1 → 2*Real.pi*w ≤ 1 → (w^2)⁻¹ ≤ Real.exp (5*n) →
      ∀ {g h r R : ℝ}, 0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 →
        B*w ≤ r → r ≤ 1 → 2*Real.pi*R < r →
      ∀ (b b' c : Sample Z) (ω : Z) (z : UnitTorus) {P : UnitTorusOperator} {E : Set UnitTorus},
      MeasurableSet E → E ⊆ Metric.closedBall z (M*n*w) →
      Plateau P (Profile.radius z r) E →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
      Ready hG b ω w D δ → Ready hG b' ω w D δ → Ready hG c ω w D δ →
      speed w (c.A ω) → Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      ∀ t : ℝ, t/2 = w^2 →
      h⁻¹*(∫ x in Set.Ioc (0:ℝ) h, ‖jump b b' ω P g (w^2) 1 x‖) ≤
        Seed.weight E (allowanceAt D h n g δ/w^2) δ t c ω := by
  obtain ⟨κ,hκ,hk⟩ := Decay.uniform hd hD
  obtain ⟨B,hB,hr⟩ := annulus (Z := Z)
  refine ⟨B,hB,?_⟩
  filter_upwards [comparison (Z := Z) M δ κ hd hκ] with n hn
  intro w hl hu hπ hb g h r R hg hg₁ hh hh₁ he hr₁ hr₂ hr₃ b b' c ω z P E hE hs p
    G hG ha ha' hc hf hi hi' t ht
  have hw := (Real.exp_pos _).trans_le hl
  have hp := p.restricts hs
  have he₀ := boost_pos c ω Screen.iso (sq_pos_of_pos hw) hd.le hc.gap
  obtain ⟨s,h₁,h₂⟩ := hr hw hr₁ hr₂ hr₃ hD b b' c ω z p hp.norm hG hc.kinetic hc.bounded
    hf he₀ hi hi'
  exact hn w hl hu (C := loss D+3) (K := Real.sqrt (1+2*loss D)) hb hg hg₁ hh hh₁ he (by unfold loss; positivity) (Real.sqrt_nonneg _)
    b b' c ω Screen.iso hp ha.gap (hk hw hu hπ b ω hG ha.kinetic ha.bounded z)
    ha'.gap (hk hw hu hπ b' ω hG ha'.kinetic ha'.bounded z) hc.gap s h₁ h₂ E (p.mass hE) t ht

end Critical.Collar
