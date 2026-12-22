import Critical.AnnulusFrozenGeometry

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenPureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample Z)

/-- Applicable to both the physical samples and the finite tape. -/
theorem pure_shifted (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (m.rawTest r (pick (hd₀) s.small (matrixHeat G hG)) n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hc : ∀ t : ℝ, 0 < t →
      ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ (δ₀)/16/t)
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat H hH) := by
  intro j hj
  let a := matrixHeat G hG
  let l := (f.flow r hn b).layer b j
  let w := Real.sqrt (r.t (j+1))
  let p := pick (hd₀) s.small a
  let F (d : HeatSymbol) := (m.probes w).run l.start d (r.t (j+1)) (m.C*n*w) ω
  have h₁ := m.moment hH (r.pos (j+1)) (r.unit (j+1) hj)
  have h₂ : l.start.ref = b.ref := f.principal r hn b j
  have hp : ‖Screen.corr p (r.t (j+1)) - Screen.corr (matrixHeat H hH) (r.t (j+1))‖ ≤
      (δ₀)/8/r.t (j+1) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Screen.corr a (r.t (j+1))) _).trans ?_
    exact (add_le_add (cost (hd₀) s.small (r.pos _) a) (hc _ (r.pos _))).trans_eq (by ring)
  exact boxes (u := l.full ω) (a := matrixHeat H hH) m.width (hd₀)
    (r.pos (j+1)) le_rfl (fit.patch r (j+1) hj) b l.start ω (congrArg Kinetic.D h₂)
    hG hg (hv ω) (fit.moment r hn (f.paint r hn b) b j hj ω (matrixHeat H hH) h₁)
    m.d (η j) (m.rawTest r p n j l.start) (by rw [f.change, hf])
    m.H (F p) Basic.spare (Basic.upper (hd₀)) hp (fun _ => rfl)

theorem pure_geometry (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (m.rawTest r (pick (hd₀) s.small (matrixHeat G hG)) n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat G hG) :=
  pure_shifted m r hG hn b f η hf hG (fun _ ht => by
    rw [sub_self,norm_zero]; have := s.pos; positivity) fit hg hv ω

theorem physical (hclose : matrixCube G ((δ₀)/256))
    (d : Sample (Space Ω))
    (fit : Fits s N n m.width.B) (hg : d.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, d.V ω (torusMultiplication χ u) =
      torusMultiplication χ (d.V ω u)) (ω : Space Ω) :
    ((m.rule W r (fixed (hd₀) s.small) n).flow r hn d).Geometry d ω (matrixHeat G hG) := by
  rw [fixed_rule_eq]
  exact pure_geometry m r hG hn d _ (m.input W r n) (fun _ _ => by
    rw [pinned _ _ (close_matrix hG (hd₀) hclose)]; rfl) fit hg hv ω

end Critical.Shield.Frozen

