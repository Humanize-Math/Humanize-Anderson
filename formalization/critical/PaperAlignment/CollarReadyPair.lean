import PaperAlignment.CollarReadyAverage
import PaperAlignment.CollarBare

/-! Pointwise comparison for the actual cell in both systems of units.
The support, transition cutoffs, and local commutator estimates follow
from the same unshifted hypotheses on the refreshed operator. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

theorem paired_at_ready :
    ∃ B : ℝ, 0 < B ∧ ∀ {w ρ R D δ : ℝ}, 0 < w → B*w ≤ ρ → ρ ≤ 1 →
      2*Real.pi*R < ρ → 0 ≤ D → 0 < δ →
      ∀ (b b' c : Sample Z) (ω : Z) (z : UnitTorus) {G : KineticMatrix}
        (hG : matrixCube G (1/8)), Ready hG c ω w D δ → speed w (c.A ω) →
      Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      (∀ u, c.A ω (unitTorusDomainConjugation u) = unitTorusL2Conjugation (c.A ω u)) →
      ∀ {P : UnitTorusOperator} {E : Set UnitTorus} (hE : MeasurableSet E),
      Plateau P (Profile.radius z ρ) E →
      ∀ {r σ g x : ℝ}, w^2 ≤ r → 0 < σ → 0 < g → g ≤ 1 → x ∈ Set.Icc (0:ℝ) 1 →
      ∀ f l : UnitTorusL2, unitTorusL2Conjugation l = l →
      (∀ W, Dissipative W σ → RealShift W → ‖W‖ ≤ 3 →
        ‖⟪l,(scaled b' ω P g (w^2) r W x - scaled b ω P g (w^2) r W x) f⟫_ℂ‖ ≤
          Units.price (Collar.loss D) * (w^2/r)⁻¹ *
          local_size c ω E hE (w^2) r W f * local_size c ω E hE (w^2) r W l *
          (General.loss W σ ^ 3 + ‖localQ b' ω P g (w^2) r W x‖ +
            ‖localQ b ω P g (w^2) r W x‖)) ∧
      (σ ≤ 1 →
        ‖⟪l,(scaled b' ω P g (w^2) r (scalar σ) x - scaled b ω P g (w^2) r (scalar σ) x) f⟫_ℂ‖ ≤
          (1920*((Collar.loss D+3)+2)^2 *
            Frame.cost (Collar.loss D+3) (Real.sqrt (1+2*Collar.loss D)) ^ 2) * (w^2/r)⁻¹ *
          scalar_size c ω E hE (w^2) r σ f * scalar_size c ω E hE (w^2) r σ l *
          (8 + ‖localQ b' ω P g (w^2) r (scalar σ) x‖ +
            ‖localQ b ω P g (w^2) r (scalar σ) x‖)) := by
  obtain ⟨B,hB,hl⟩ := Profile.layouts
  refine ⟨B,hB,?_⟩
  intro w ρ R D δ hw hr₁ hr₂ hr₃ hD hδ b b' c ω z G hG hready hf hi hi' hM P E hE p
    r σ g x htr hs hg hg' hx f l hreal
  obtain ⟨hq,k,hk,hc,⟨s⟩⟩ := hl hw hr₁ z
  have ht := sq_pos_of_pos hw
  have hr := ht.trans_le htr
  have hρ := (mul_pos hB hw).trans_le hr₁
  have hd : 0 ≤ Collar.loss D := by unfold Collar.loss; positivity
  have hm := allowance c ω hG hready.kinetic hw hready.bounded hD hk hc
  have hgap := boost_pos c ω Screen.iso ht hδ.le hready.gap
  have hp : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [p.acts u] with y hy
    rw [hy,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.norm y)
  constructor
  · intro W hW hw' hn
    exact regional_pair b b' c ω s p hE hp hd (hf _ hq) hm hgap
      (hi.high hρ hr₂ hr₃) (hi'.high hρ hr₂ hr₃) hM hr htr ht hs hW hw' hn hg hg' hx f l hreal
  · intro hn
    exact regional_scalar b b' c ω s p hE hp hd (hf _ hq) hm hgap
      (hi.high hρ hr₂ hr₃) (hi'.high hρ hr₂ hr₃) hM hr htr ht hs hn hg hg' hx f l hreal

#print axioms paired_at_ready
end Critical.Collar.Units
