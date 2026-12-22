import Critical.CollarPin

/-! The threshold for this estimate is chosen before the number of
layers, the sample space and the random mask. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
def Uniform (M D δ n : ℝ) : Prop :=
  ∀ w : ℝ,
      Real.exp (-3*n) ≤ w → w ≤ 1 → 2*Real.pi*w ≤ 1 → (w^2)⁻¹ ≤ Real.exp (5*n) →
      ∀ {g h r R : ℝ}, 0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 →
        n*w ≤ r → r ≤ 1 → 2*Real.pi*R < r →
      ∀ {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z) (z : UnitTorus) {P : UnitTorusOperator} {E : Set UnitTorus},
      MeasurableSet E → E ⊆ Metric.closedBall z (M*n*w) →
      Plateau P (Profile.radius z r) E →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
      Ready hG b ω w D δ → Ready hG b' ω w D δ → Ready hG c ω w D δ →
      speed w (c.A ω) → Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      ∀ t : ℝ, t/2 = w^2 →
      h⁻¹*(∫ x in Set.Ioc (0:ℝ) h, ‖jump b b' ω P g (w^2) 1 x‖) ≤
        Seed.weight E (allowanceAt D h n g δ/w^2) δ t c ω

theorem eventually_uniform (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, Uniform M D δ n := by
  obtain ⟨B,hB,h⟩ := prepared (Z := Unit) M D δ hd hD
  filter_upwards [h,eventually_ge_atTop B] with n he hn
  intro w hl hu hπ hb g h r R hg hg₁ hh hh₁ hs hr₁ hr₂ hr₃ Z _ b b' c ω z P E hE hf p
    G hG ha ha' hc hv hi hi' t ht
  have hw := (Real.exp_pos _).trans_le hl
  have h₀ := he w hl hu hπ hb hg hg₁ hh hh₁ hs
    ((mul_le_mul_of_nonneg_right hn hw.le).trans hr₁) hr₂ hr₃ (pin b ω)
    (pin b' ω) (pin c ω) () z hE hf p hG (pinned b ω ha) (pinned b' ω ha')
    (pinned c ω hc) hv hi hi' t ht
  have ht' : 0 < t := by linarith only [ht,sq_pos_of_pos hw]
  rw [pinned_jump b ω b' hg (sq_pos_of_pos hw),
    weights (pin c ω) c () ω rfl rfl E _ _ ht'] at h₀
  exact h₀

end Critical.Collar
