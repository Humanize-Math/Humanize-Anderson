import Critical.ContactCeiling
import Critical.ContactRegular
import Critical.NodeSilence
import Critical.CollarSite

/-! Scalar comparison on the resampled tape. Inactivity gives
pointwise equality on the entire admissible displacement interval. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Collar.Node Trajectory.FirstContact


variable (T : UnitTorusOperator) (f : UnitTorusL2) (t : Fin (r.tiles j).n)
  {z : UnitTorus} {R w ρ M h : ℝ} {E : Set UnitTorus}
  {δ : ℝ} (o : ActiveRadius δ N)

def scoreDifference (z : Experiment j (r.tiles j).n) :=
  scoreJump (m.staged i r B c d a hn j j) z.1 t z.2.1 T f (coupling i.strength i.ε)

theorem zero_score (z : Experiment j (r.tiles j).n)
    (hz : z.2.1 ∉ m.event i r B c d a hn j t) :
    m.scoreDifference i r B c d a hn j T f t z = 0 := by
  have he := (m.panel i r B c d a hn j j).sample_eq (m.staged i r B c d a hn j j)
    rfl t z.1 (ω := z.2.1) hz
  rw [scoreDifference,scoreJump,scalarValue,scalarValue,twoEntry,twoEntry,
    Trajectory.FirstContact.two,Trajectory.FirstContact.two,he,sub_self]

def chargeScore (E : Set UnitTorus) (y : Experiment j (r.tiles j).n) :=
  (m.event i r B c d a hn j t).indicator (fun _ => (1:ℝ)) y.2.1 *
    localCharge (m.staged i r B c d a hn j j) y.1 y.2.2 T f E (coupling i.strength i.ε) o.w

theorem score_cost (φ : UnitTorusMollifier) {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (hg : s.Good N n) (hn' : 2 ≤ n)
    (hp : Principal (matrixKinetic G hG)) (hB : 0 < B) (hτ : τ*(|c-1| + B/i.ε^2) ≤ 1/8)
    (hj : j < r.k) (hc : Large M uniformCost s.δ n)
    (h₁ : Ranges M n w R ρ z E) (h₂ : Rate 8 n s.δ h (coupling i.strength i.ε))
    (hw : w = Real.sqrt (r.t (j+1)/2))
    (hs : i.ε*φ.radius ≤ R) (hm : h*(w^2)⁻¹ ≤ (B/2)/i.ε^2)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (hT : HeatProfile T) (hf : unitTorusL2Conjugation f = f)
    (hz : (w^2)⁻¹*((coupling i.strength i.ε)^5)⁻¹ ≤ Real.exp (5*n))
    (ho : w^2 = o.w^2/2) (hq : SmallBounds M uniformCost s.δ n)
    (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    m.Straight i r B c d a hn j φ z R w b h X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z ρ →
    Nonempty (ExtraLift.Collar (fun y => |m.scoreDifference i r B c d a hn j T f t (X y)|)
      b h (m.chargeScore i r B c d a hn j T f t o E (X b))
      (scoreCost f uniformCost s.δ n (coupling i.strength i.ε)*(o.w^2)⁻¹)) := by
  intro d a l hx he
  rw [chargeScore]
  by_cases hy : (X b).2.1 ∈ m.event i r B c d a hn j t
  swap
  · rw [Set.indicator_of_not_mem hy,zero_mul]
    refine empty_charge ?_ ?_
    · exact mul_nonneg (score_nonneg (by unfold uniformCost; positivity) s.pos h₂.first)
        (by positivity)
    · intro y h
      rw [m.zero_score i r B c d a hn j T f t _
        (mt (m.same_event i r B c d a hn j t (hx.masks y h)).mp hy),abs_zero]
  rw [Set.indicator_of_mem hy,one_mul]
  subst w
  let w := Real.sqrt (r.t (j+1)/2)
  obtain ⟨q'⟩ := Collar.response φ z i.positive hs w
  have hh := m.replay_ready i r B c hn j hG fit hg hn' hp hB hτ hj
  obtain ⟨hc₁,hc₂⟩ := hh (X b).1 (X b).2.2
  refine scalar_patch l (X b).1 t (X b).2.1 (X b).2.2 q' hc hq
    (by unfold uniformCost; positivity) s.pos h₁ h₂ hG (fun _ => (hh _ _).1) hc₁ hc₂ he
    (m.reflects i r B c d a hn j hd _ _) hT hf hz o.radius.1 ho _ _ ?_
  intro y h
  refine ⟨(X (b+y)).2.1,?_,?_⟩
  · rw [scoreDifference,hx.fixed y h]
  · have hc' := clear_segment i B q' h₂.last hB hx.clear (hx.signal y h)
      (Set.Ioc_subset_Icc_self h) hm
    have hc₀ : Clear i B ((X b).2.1 0) := by
      apply clear_of_bounds
      intro f
      exact (clear_bounds i _ (by positivity) hx.clear f).trans
        (div_le_div_of_nonneg_right (by linarith only [hB]) (sq_nonneg _))
    exact fun _ => m.tape_line i r B c d a hn j q' y (hx.masks y h) (hx.signal y h) hc₀ hc' _

end Critical.Shield.Method
