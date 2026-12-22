import Critical.CollarRanges
import Critical.CollarReplay
import Critical.CollarClear
import Critical.CollarEmpty

/-! Spectral transfer on a segment of the actual finite tape.
No estimate on an integral of a resolvent is an input. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable (φ : UnitTorusMollifier) (t : Fin (r.tiles j).n)
  {z : UnitTorus} {R w ρ M h A : ℝ} {a₀ : ℕ} {E : Set UnitTorus}

structure Straight (z : UnitTorus) (R w b h : ℝ) (X : ℝ → Experiment j (r.tiles j).n) : Prop where
  clear : Clear i (B/2) ((X b).2.1 0)
  fixed : ∀ u ∈ Set.Ioc (0:ℝ) h, (X (b+u)).1 = (X b).1
  masks : ∀ u ∈ Set.Ioc (0:ℝ) h, m.Preserves i r B c d a hn j (X b).2.1 (X (b+u)).2.1
  signal : ∀ u ∈ Set.Ioc (0:ℝ) h, (X (b+u)).2.1 0 =
    (X b).2.1 0 + (u:ℂ) • φ.coordinateProfile i.positive (direction z R w)

theorem line_cost {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (hg : s.Good N n) (hn' : 2 ≤ n)
    (hp : Principal (matrixKinetic G hG)) (hB : 0 < B) (hτ : τ*(|c-1| + B/i.ε^2) ≤ 1/8)
    (hj : j < r.k) (hc : Uniform M uniformCost s.δ n)
    (h₁ : Ranges M n w R ρ z E) (h₂ : Rate a₀ n s.δ h (coupling i.strength i.ε))
    (hw : w = Real.sqrt (r.t (j+1)/2))
    (hs : i.ε*φ.radius ≤ R) (hm : h*(w^2)⁻¹ ≤ (B/2)/i.ε^2)
    (ha : Collar.threshold uniformCost s.δ n (r.t (j+1)) a₀ ≤ A)
    (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    m.Straight i r B c d a hn j φ z R w b h X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z ρ →
    RankBound l (X b).1 t n →
    Nonempty (Anchor (fun v => m.jumpCost i r B c d a hn j t (X v)) b h
      (m.spectralCost i r B c d a hn j t E A s.δ (X b))) := by
  intro d a l hx he hr
  by_cases hv : (X b).2.1 ∈ m.event i r B c d a hn j t
  swap
  · exact m.silent i r B c d a hn j t X b h E A s.δ hv hx.masks
  rw [spectralCost,Set.indicator_of_mem hv]
  subst w
  let w := Real.sqrt (r.t (j+1)/2)
  obtain ⟨q⟩ := Collar.response φ z i.positive hs w
  have hh := m.replay_ready i r B c hn j hG fit hg hn' hp hB hτ hj
  obtain ⟨hc₁,hc₂⟩ := hh (X b).1 (X b).2.2
  have ht : l.t/2 = w^2 := (Real.sq_sqrt (half_pos (r.pos (j+1))).le).symm
  refine Collar.site l (X b).1 t (X b).2.1 (X b).2.2 q hc (by unfold uniformCost; positivity)
    s.pos h₁ h₂ ht hG (fun _ => (hh _ _).1) hc₁ hc₂ he hr _ _ _ ha ?_
  intro u hu
  refine ⟨(X (b+u)).2.1,?_,?_⟩
  · rw [jumpCost,hx.fixed u hu]
  · have hc' := clear_segment i B q h₂.last hB hx.clear (hx.signal u hu)
      (Set.Ioc_subset_Icc_self hu) hm
    have hc₀ : Clear i B ((X b).2.1 0) := by
      apply clear_of_bounds
      intro y
      exact (clear_bounds i _ (by positivity) hx.clear y).trans
        (div_le_div_of_nonneg_right (by linarith only [hB]) (sq_nonneg _))
    exact fun _ => m.tape_line i r B c d a hn j q u (hx.masks u hu) (hx.signal u hu) hc₀ hc' _

end Critical.Shield.Method
