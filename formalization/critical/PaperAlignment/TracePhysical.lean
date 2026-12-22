import PaperAlignment.TraceTransfer
import Critical.ScalarPrefix

/-! The local costs of the actual clipped Hamiltonian.
Only the unit-damping estimate is used in their construction. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1200000

variable {β N L B c x : ℝ} {i : Cutoff} {q : Plan β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {d : Kinetic}


variable {r : Mesh q.setup N (micro L B i)}
    {hn : 0 < (⌊i.length⌋₊:ℝ)} {p : Paint (Ω × ℝ)}
namespace EarlyTests
variable (z : EarlyTests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p)
    (h : Start φ W q.setup L B N i)
    (hv : q.setup.potential/micro L B i ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000)
    (A : Ω × ℝ → Hamiltonian) (ha : ∀ ω, ∀ u : UnitTorusDomain,
      A ω u = d.D u + fixedMassPerturbation i.strength i.ε (c-1)
        (Resampling.field φ W i ω) (u:UnitTorusL2))

def tiles {τ : ℝ} (r : Mesh q.setup N τ) (hN : 1 ≤ N) (j : ℕ) :
    Regions (r.tiles j).n (r.t (j+1)) :=
  if hj : j < r.k then
    (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj)
      (mul_pos q.spread (zero_lt_one.trans_le hN))
  else
    { E := fun _ => ∅
      M := 0
      B := (r.tiles j).n * Real.sqrt (r.t (j+1)/2)^4
      pos := ⟨le_rfl,by positivity⟩
      measurable := fun _ => MeasurableSet.empty
      overlap := by simp
      number := le_rfl }

def costs {η : ℝ}
    (hs : ∀ j < r.k, Local (normalProduct P : Measure (Ω × ℝ))
      ((p.flow r hn).layer (sample φ W B i c d) j) ((p.masks r).cell j)
      ((r.tiles j).region (q.R*N)) (q.A N (r.t (j+1))) q.δ
      ((r.t (j+1))^2 * Real.exp η)) :
    (z.physical h hv hp hm hx A ha).LocalCosts (q.setup.loss.factor N) := by
  have hN : 1 ≤ N := by linarith only [h.good.1.2.1]
  refine {
    run := fun ω => ⟨(p.flow r hn).run _ ω hp (h.clipped hm d ω) h.good (z.boxes ω),hv⟩
    large := fun j hj => (micro_bottom h.hl h.hb h.bottom h.high).trans (r.first _ hj)
    b := (p.masks r).cell
    keys := fun _ _ => rfl
    e := tiles (q := q) r hN
    A₀ := fun j => q.A N (r.t (j+1))
    err := fun j => (r.t (j+1))^2 * Real.exp η
    positive := mul_nonneg q.setup.loss.pos.le (Real.rpow_nonneg (zero_le_one.trans hN) _)
    signs := fun j _ => ⟨(q.A_pos hN (r.pos (j+1))).le,by positivity⟩
    price := ?_
    local_cost := ?_ }
  · intro j hj
    change j < r.k at hj
    simp only [tiles,dif_pos hj]
    exact q.price hN (r.pos (j+1))
  · intro j hj
    change j < r.k at hj
    simp only [tiles,dif_pos hj]
    exact hs j hj

theorem count (j : ℕ) (hj : j < r.k) :
    ((r.tiles j).n:ℝ)*(r.t (j+1))^2 ≤ 1 :=
  count_small (r.pos _) ((r.tiles j).number (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit (j+1) hj⟩))

end EarlyTests
end Critical.Seed
