import Critical.NodeEvaluate

/-! Local comparison for every readout node on the original mesh.
The bound uses the refreshed sample at the anchor only. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {σ g H h w r R₀ M δ n D d v : ℝ} {a : ℕ} {W : UnitTorusOperator}
  {z : UnitTorus} {E : Set UnitTorus} {G : KineticMatrix}

def estimateAt (D H w d n g h δ : ℝ) :=
  2*tariff (loss D+3) (Real.sqrt (1+2*loss D)) H (w^2) d*
    (1^3+2*allowance δ h n g)

def Large (M D δ n : ℝ) : Prop :=
  Bounds M D δ n ∧
  ∀ {w r R : ℝ} {z : UnitTorus} {E : Set UnitTorus}, Ranges M n w r R z E →
  ∀ (b b' c : Sample Unit) {P : UnitTorusOperator}, Plateau P (Profile.radius z r) E →
  ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)), Ready hG c () w D δ →
    speed w (c.A ()) → Exterior (b.A ()) (c.A ()) z R → Exterior (b'.A ()) (c.A ()) z R →
    ∃ s : Geometry (c.A ()) P (w^2) (loss D+3) (Real.sqrt (1+2*loss D)),
      s.Same (b.A ()) ∧ s.Same (b'.A ()) ∧ Flat s

theorem large (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, Large M D δ n := by
  obtain ⟨B,hB,ha⟩ := flat_annulus (Z := Unit)
  filter_upwards [bounds M D δ hd hD,eventually_ge_atTop B] with n hn hb
  refine ⟨hn,?_⟩
  intro w r R z E hw b b' c P hp G hG h
  have hh := (Real.exp_pos _).trans_le hw.lower
  have hx := boost_pos c () Screen.iso (sq_pos_of_pos hh) hd.le h.gap
  intro hf ha' hb'
  exact ha hh ((mul_le_mul_of_nonneg_right hb hh.le).trans hw.center) hw.small hw.shell hD
    b b' c () z hp (hp.restricts hw.outer).norm hG h.kinetic h.bounded hf hx ha' hb'

theorem patch (h₀ : Large M D δ n) (hd : 0 < δ) (hD : 0 ≤ D)
    (hw : Ranges M n w r R₀ z E) (hg : Rate a n δ h g)
    (hG : matrixCube G (1/8)) (ha : Ready hG b ω w D δ) (ha' : Ready hG b' ω w D δ)
    (hc : Ready hG c ω w D δ)
    (hf : speed w (c.A ω)) (he₁ : Exterior (b.A ω) (c.A ω) z R₀)
    (he₂ : Exterior (b'.A ω) (c.A ω) z R₀)
    (hs : 1 ≤ σ) (hu : w^2*σ ≤ 1)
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
  exact evaluate b b' c ω s hr h₁ h₂ hw hg hG ha ha' h₀.1 hs hu
    (by unfold loss; positivity) (Real.sqrt_nonneg _) hp hP hj hF he hv
    (boost_pos c ω Screen.iso ht hd.le hc.gap) hH J x F htest hfee

end Critical.Collar.Node
