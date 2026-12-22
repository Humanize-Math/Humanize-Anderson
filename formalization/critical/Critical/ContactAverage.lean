import Critical.NodePatch

/-! Below unit damping the displacement average uses the product
(w² σ)⁻¹. Only the local spectral average sees this extra condition. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

def SmallBounds (M D δ n : ℝ) : Prop :=
  ∀ {w r R g h σ : ℝ} {a : ℕ} {z : UnitTorus} {E : Set UnitTorus},
      Ranges M n w r R z E → Rate a n δ h g → 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      ∀ {P : UnitTorusOperator}, Plateau P (Profile.radius z r) E →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z),
      Ready hG b ω w D δ →
      (∫ u in Set.Ioc (0:ℝ) h, ‖LocalAverage.test b ω P g (w^2) σ u‖) ≤
        h*allowance δ h n g

theorem small_bounds (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, SmallBounds M D δ n := by
  obtain ⟨κ,hκ,hk⟩ := Decay.uniform hd hD
  filter_upwards [local_average (Ω := Unit) M δ κ hd hκ] with n hn
  intro w r R g h σ a z E hw hr hs' hb P p G hG Z _ b ω ha
  have hw' := (Real.exp_pos _).trans_le hw.lower
  have ht := sq_pos_of_pos hw'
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

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {K U σ g H h w r R₀ M δ n D d v : ℝ} {a : ℕ} {W : UnitTorusOperator}
  {z : UnitTorus} {E : Set UnitTorus} {G : KineticMatrix}

theorem evaluate_below (s : Geometry (c.A ω) P (w^2) C K) (hr : Flat s)
    (hb : s.Same (b.A ω)) (hb' : s.Same (b'.A ω))
    (hw : Ranges M n w r R₀ z E) (hg : Rate a n δ h g)
    (hG : matrixCube G (1/8)) (ha : Ready hG b ω w D δ) (ha' : Ready hG b' ω w D δ)
    (hq : SmallBounds M D δ n) (hs' : 0 < σ) (hx : (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n)) (hu : w^2*σ ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hp : Plateau P (Profile.radius z r) E) (hP : P.adjoint = P)
    (hj : ∀ u, P (unitTorusL2Conjugation u) = unitTorusL2Conjugation (P u))
    (hF : Forward (base c ω σ) W R f d) (he : Reflects (c.A ω))
    (hv : d^2*v^2 = 2*w^2)
    (hpos : Positive (boost (c.A ω) (w^2)))
    (hH : 1 + ‖W‖*σ⁻¹ ≤ H) (J : ℝ → ℝ) (x F : ℝ)
    (htest : ∀ u ∈ Set.Ioc (0:ℝ) h, Test b b' ω P g (w^2) σ u W f (J (x+u)))
    (hfee : 2*tariff C K H (w^2) d*(1^3+2*allowance δ h n g) ≤ F) :
    Nonempty (ExtraLift.Collar J x h (normCost W R f E d v) F) := by
  have hw' := (Real.exp_pos _).trans_le hw.lower
  have ht := sq_pos_of_pos hw'
  have hH' : 1 ≤ H := (le_add_of_nonneg_right (by positivity)).trans hH
  let U := size E f (((d^2:ℝ):ℂ) • W) (reduced d R) d v
  obtain ⟨y,hy,hz⟩ := data c ω (hp.mass hw.meas) ht hv he hj hF
  have hn : 0 ≤ normCost W R f E d v := ExtraLift.local_nonneg _ _ _ _ _
  have h₀ := hq hw hg hs' hx hp hG b ω ha
  have h₁ := hq hw hg hs' hx hp hG b' ω ha'
  refine average (U := U) ht hc hH' hn rfl (test_continuous b' ω P hg.first ht hs')
    (test_continuous b ω P hg.first ht hs') h₁ h₀ ?_ hfee
  intro u hux
  obtain ⟨T,T',⟨hi,hl⟩,⟨hi',hl'⟩,hle⟩ := htest u hux
  have hu' : w^2*(u*(g/w^2)) ≤ 1 := by
    rw [show w^2*(u*(g/w^2)) = u*g by field_simp]
    exact (mul_le_of_le_one_left hg.first.le (hux.2.trans hg.unit)).trans hg.last
  have hb₀ := two b b' c ω s hr hb hb' y ht hs' hu hc hk (hp.restricts hw.outer).norm hP
    (div_pos hg.first ht) (mul_nonneg hux.1.le (div_pos hg.first ht).le) hu'
    hpos hi hl hi' hl' hH
  dsimp only at hb₀
  rw [hy,hz] at hb₀
  exact (mul_le_mul_of_nonneg_left hle ht.le).trans hb₀

theorem patch_below (h₀ : Large M D δ n) (hq : SmallBounds M D δ n) (hd : 0 < δ) (hD : 0 ≤ D)
    (hw : Ranges M n w r R₀ z E) (hg : Rate a n δ h g)
    (hG : matrixCube G (1/8)) (ha : Ready hG b ω w D δ) (ha' : Ready hG b' ω w D δ)
    (hc : Ready hG c ω w D δ)
    (hf : speed w (c.A ω)) (he₁ : Exterior (b.A ω) (c.A ω) z R₀)
    (he₂ : Exterior (b'.A ω) (c.A ω) z R₀)
    (hs : 0 < σ) (hx : (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n)) (hu : w^2*σ ≤ 1)
    (hp : Plateau P (Profile.radius z r) E) (hP : P.adjoint = P)
    (hj : ∀ u, P (unitTorusL2Conjugation u) = unitTorusL2Conjugation (P u))
    (hF : Forward (base c ω σ) W R f d) (he : Reflects (c.A ω))
    (hv : d^2*v^2 = 2*w^2)
    (hH : 1 + ‖W‖*σ⁻¹ ≤ H) (J : ℝ → ℝ) (x F : ℝ)
    (htest : ∀ u ∈ Set.Ioc (0:ℝ) h, Test b b' ω P g (w^2) σ u W f (J (x+u)))
    (hfee : estimateAt D H w d n g h δ ≤ F) :
    Nonempty (ExtraLift.Collar J x h (normCost W R f E d v) F) := by
  obtain ⟨s,h₁,h₂,hr⟩ := h₀.2 hw (pin b ω) (pin b' ω) (pin c ω) hp hG
    (pinned c ω hc) hf he₁ he₂
  have ht := sq_pos_of_pos ((Real.exp_pos _).trans_le hw.lower)
  exact evaluate_below b b' c ω s hr h₁ h₂ hw hg hG ha ha' hq hs hx hu
    (by unfold loss; positivity) (Real.sqrt_nonneg _) hp hP hj hF he hv
    (boost_pos c ω Screen.iso ht hd.le hc.gap) hH J x F htest hfee

end Critical.Collar.Node
