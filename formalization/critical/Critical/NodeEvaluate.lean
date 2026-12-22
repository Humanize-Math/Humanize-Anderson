import Critical.NodeInput
import Critical.NodePair
import Critical.NodeUniform
import Critical.NodeTariff

/-! An averaged bound for the actual scalar entry at a positive
node. Q and the reference solution use the same anchored operator
throughout the integration in the displacement x. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 720000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {K U σ g H h w r R₀ M δ n D d v : ℝ} {a : ℕ} {W : UnitTorusOperator}
  {z : UnitTorus} {E : Set UnitTorus} {G : KineticMatrix}

def normCost (W R : UnitTorusOperator) (f : UnitTorusL2) (E : Set UnitTorus) (d v : ℝ) :=
  ExtraLift.localSq E f (((d^2:ℝ):ℂ) • W) (reduced d R) v

def Shifted (b : Sample Z) (ω : Z) (P : UnitTorusOperator)
    (g t σ x : ℝ) (W T : UnitTorusOperator) :=
  IsDomainInverse (drive (pencil b ω P (g/t) σ x) W) T ∧ ‖T‖ ≤ σ⁻¹

def Test (b b' : Sample Z) (ω : Z) (P : UnitTorusOperator)
    (g t σ x : ℝ) (W : UnitTorusOperator) (f : UnitTorusL2) (V : ℝ) :=
  ∃ T T' : UnitTorusOperator,
    Shifted b ω P g t σ x W T ∧ Shifted b' ω P g t σ x W T' ∧
    V ≤ ‖⟪f,(T'-T) f⟫_ℂ‖

theorem evaluate (s : Geometry (c.A ω) P (w^2) C K) (hr : Flat s)
    (hb : s.Same (b.A ω)) (hb' : s.Same (b'.A ω))
    (hw : Ranges M n w r R₀ z E) (hg : Rate a n δ h g)
    (hG : matrixCube G (1/8)) (ha : Ready hG b ω w D δ) (ha' : Ready hG b' ω w D δ)
    (hq : Bounds M D δ n) (hs : 1 ≤ σ) (hu : w^2*σ ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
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
  have hs' := zero_lt_one.trans_le hs
  have hH' : 1 ≤ H := (le_add_of_nonneg_right (by positivity)).trans hH
  let U := size E f (((d^2:ℝ):ℂ) • W) (reduced d R) d v
  obtain ⟨y,hy,hz⟩ := data c ω (hp.mass hw.meas) ht hv he hj hF
  have hn : 0 ≤ normCost W R f E d v := ExtraLift.local_nonneg _ _ _ _ _
  have h₀ := hq hw hg hs hp hG b ω ha
  have h₁ := hq hw hg hs hp hG b' ω ha'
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

end Critical.Collar.Node
