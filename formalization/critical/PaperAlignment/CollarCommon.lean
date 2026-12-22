import PaperAlignment.CollarPaperCell

/-! A common choice of the translation, support set and fixed good anchor.
The bounds are uniform over the damping and the two deterministic test functions. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

def CellPair (P : UnitTorusOperator) (hE : MeasurableSet E)
    (w D g r σ h : ℝ) : Prop :=
    ∀ x ∈ Set.Icc (0:ℝ) h, ∀ f l : UnitTorusL2, unitTorusL2Conjugation l = l →
      (∀ W, Damping W σ →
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
            ‖localQ b ω P g (w^2) r (scalar σ) x‖))

def CellAverage (P : UnitTorusOperator) (p : ℕ) (n w δ g r σ h : ℝ) : Prop :=
    ∀ W, Damping W σ →
      h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖localQ b ω P g (w^2) r W x‖) ≤
          avgConstant δ * n^(49+p+p) * (1 + ‖W‖ / σ)

theorem one_cell (p : ℕ) (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∃ B > 0, ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-2*n) ≤ w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {ρ R ε : ℝ} (φ : UnitTorusMollifier) (hε : 0 < ε), ε*φ.radius ≤ ρ →
      B*w ≤ ρ → ρ ≤ 1 → 2*Real.pi*R < ρ →
      ∀ (z : UnitTorus) {E : Set UnitTorus} (hE : MeasurableSet E),
      Metric.closedBall z (16*ρ) ⊆ E → E ⊆ Metric.closedBall z (M*n*w) →
      ∃ d : Response φ hε z ρ w,
      ∀ r : ℝ, w^2 ≤ r → r ≤ 1 →
      ∀ {σ g h : ℝ}, Real.exp (-n) ≤ σ → 0 < g → g ≤ 1 → 0 < h → h ≤ 1 →
      h*g*δ⁻¹ ≤ 1/8 → h⁻¹ ≤ n^p → g⁻¹ ≤ n^p →
      ∀ (b b' c : Sample Z) (ω : Z) {G : KineticMatrix}
        (hG : matrixCube G (1/8)), Ready hG b ω w D δ → Ready hG b' ω w D δ →
      Ready hG c ω w D δ → speed w (c.A ω) →
      Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      (∀ u, c.A ω (unitTorusDomainConjugation u) = unitTorusL2Conjugation (c.A ω u)) →
      CellAverage b ω d.P p n w δ g r σ h ∧ CellAverage b' ω d.P p n w δ g r σ h ∧
        CellPair b b' c ω d.P hE w D g r σ h := by
  obtain ⟨B,hB,hpair⟩ := paired_at_ready (Z:=Z)
  refine ⟨B,hB,?_⟩
  filter_upwards [averaged_at_ready (Z:=Z) p M D δ hd hD] with n hn
  intro w hl hu hπ ρ R ε φ hε hφ hρ hρ' hR z E hE hin hout
  obtain ⟨d⟩ := response φ z hε hφ w
  have hw := (Real.exp_pos _).trans_le hl
  have h := d.plateau ((mul_pos hB hw).trans_le hρ) hρ' hin
  refine ⟨d,?_⟩
  intro r hr hr' σ g a hs hg hg' ha ha' hh hx hy b b' c ω G hG h₁ h₂ h₃ hf hi hi' hM
  have hav := hn w hl hu hπ r hr hr' hs hg hg' ha ha' hh hx hy
  refine ⟨fun W hW => hav b ω z hG h₁ hout h W hW.bounds.1,
    fun W hW => hav b' ω z hG h₂ hout h W hW.bounds.1,?_⟩
  intro x hxt f l hreal
  have ht := hpair hw hρ hρ' hR hD hd b b' c ω z hG h₃ hf hi hi' hM hE h
    hr ((Real.exp_pos _).trans_le hs) hg hg' (x:=x) ⟨hxt.1,hxt.2.trans ha'⟩ f l hreal
  exact ⟨fun W hW => ht.1 W hW.bounds.1 hW.bounds.2.1 hW.bounds.2.2,ht.2⟩

#print axioms one_cell
end Critical.Collar.Units
