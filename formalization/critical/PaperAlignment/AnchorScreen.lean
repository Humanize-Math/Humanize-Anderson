import Critical.AnnulusFrozenPure
import Critical.TransitFreezeGeometry

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance anchorScreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem reference_boxes (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (m.rawTest r a n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hc : ∀ t : ℝ, 0 < t →
      ‖Screen.corr a t - Screen.corr (matrixHeat H hH) t‖ ≤ (δ₀)/8/t)
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat H hH) := by
  intro j hj
  let l := (f.flow r hn b).layer b j
  let w := Real.sqrt (r.t (j+1))
  let F (d : HeatSymbol) := (m.probes w).run l.start d (r.t (j+1)) (m.C*n*w) ω
  have h₁ := m.moment hH (r.pos (j+1)) (r.unit (j+1) hj)
  have h₂ : l.start.ref = b.ref := f.principal r hn b j
  exact boxes (u := l.full ω) (a := matrixHeat H hH) m.width (hd₀)
    (r.pos (j+1)) le_rfl (fit.patch r (j+1) hj) b l.start ω (congrArg Kinetic.D h₂)
    hG hg (hv ω) (fit.moment r hn (f.paint r hn b) b j hj ω (matrixHeat H hH) h₁)
    m.d (η j) (m.rawTest r a n j l.start) (by rw [f.change, hf])
    m.H (F a) Basic.spare (Basic.upper (hd₀)) (hc _ (r.pos _)) (fun _ => rfl)

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))

/-- The mask sees only the prescribed screening symbol. -/
theorem reference_geometry (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (m.rawTest r (matrixHeat Gₐ hₐ) n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat Gₐ hₐ) :=
  reference_boxes m r hG hn b f η hf hₐ (fun _ ht => by
    rw [sub_self,norm_zero]; have := s.pos; positivity) fit hg hv ω

variable (b₀ : Sample (Space Ω))

theorem reference_gap (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : b₀.ref.D = (matrixKinetic G hG).D) (hp : Principal b₀.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b₀.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b₀.V ω u))
    (ω : Space Ω) (hc : τ*‖b₀.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat Gₐ hₐ
    let f := (m.rawRule W r a n).flow r hn b₀
    Screen.Lower a (Screen.form (((f.layer b₀ j).start).A ω)) t (10*s.δ) := by
  intro a f
  let d := f.run b₀ ω hp hc good (reference_geometry m r hG hn b₀ hₐ
    (m.rawRule W r a n) (m.input W r n) (fun _ _ => rfl) fit hg hv ω)
  have he : d.t j = r.t j := f.time b₀ j
  exact d.evolution.at_radius hj (he.le.trans hl) (by rw [he]; exact hu)

end Critical.Shield.Frozen
