import Critical.ScalarEarlier
import Critical.ScalarMesh
import Critical.ScalarCost

/-! No small-damping assumptions on the single sites. The unit
comparison is supplied on all the masks used in the readout. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {β N L B c x : ℝ} {i : Cutoff} {q : Plan β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {d : Kinetic}


variable {r : Mesh q.setup N (micro L B i)}
    {hn : 0 < (⌊i.length⌋₊:ℝ)} {p : Paint (Ω × ℝ)}

theorem Earlier.unit {τ : ℝ} {a : Mesh q.setup N τ} {j : ℕ}
    {l : CutLayer Z (a.tiles j).n} {b : CellsData Z (a.tiles j).n}
    (h : Earlier μ q i x a j l b) (hN : 0 ≤ N) :
    OneSite μ q i x a j l b := by
  refine ⟨h.activation,?_⟩
  intro t ht u
  obtain ⟨z⟩ := h.average t ht u
  exact ⟨{ z with total := z.total.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hN])) (sq_nonneg _)) }⟩

structure EarlyTests (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (i : Cutoff) (x : ℝ) (b : Sample Z) (a : RealAxis.HeatSymbol)
    (r : Mesh q.setup N (micro L B i)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (p : Paint Z) : Prop where
  boxes : ∀ ω, (p.flow r hn).Geometry b ω a
  sites : ∀ j < r.k, Earlier μ q i x r j
    ((p.flow r hn).layer b j) ((p.masks r).cell j)

namespace EarlyTests

variable (z : EarlyTests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p)
    (h : Start φ W q.setup L B N i)
    (hv : q.setup.potential/micro L B i ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000)
    (A : Ω × ℝ → Hamiltonian) (ha : ∀ ω, ∀ u : UnitTorusDomain,
      A ω u = d.D u + fixedMassPerturbation i.strength i.ε (c-1)
        (Resampling.field φ W i ω) (u:UnitTorusL2))

def physical : Insertions (normalProduct P : Measure (Ω × ℝ)) A N q.setup.C β :=
  let t : Tests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p :=
    ⟨z.boxes,fun j hj => (z.sites j hj).unit (by linarith only [h.good.1.2.1])⟩
  h.insertions (p.flow r _) hp hm z.boxes (t.comparisons h hv hp hm hx) A ha

include z h hv hp hm hx ha in
theorem prefix_sites {m : ℕ} {v σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)
    (hσ' : σ⁻¹^2 ≤ Real.exp (4*N)) (hv' : β ≤ v)
    (hk : m ≤ r.k) (hr : r.t m ≤ Real.exp (-v*N)^2) :
    let a := z.physical h hv hp hm hx A ha
    let μ := (normalProduct P : Measure (Ω × ℝ))
    ∀ j < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
      q.setup.loss.Local σ v N (a.layer j).t
        (traceMean μ (((a.layer j).layer μ).level.Y N))
        (siteMean μ (a.inverse σ j)) t := by
  intro a μ j hj t ht
  have hj' := hj.trans_le hk
  have hN : 1 ≤ N := by linarith only [h.good.1.2.1]
  refine (z.sites j hj').comparison (L := (p.flow r hn).layer (sample φ W B i c d))
    hσ hσ' (a.scalarCost j hσ hu) hj' ht hN rfl rfl (micro_bottom h.hl h.hb h.bottom h.high) ?_ ?_
  · intro ω
    exact ⟨(p.flow r hn).run _ ω hp (h.clipped hm d ω) h.good (z.boxes ω),hv⟩
  · have hd : 0 ≤ deviation i x (micro L B i) (r.t (j+1)) := (Real.exp_pos _).le
    obtain ⟨u,ht',hu'⟩ := active r j hj' h.hl h.hb h.low h.high h.offset hx
      ⟨le_min zero_le_one hd,min_le_left _ _⟩ (min_le_right _ _)
    obtain ⟨y,hy,hy'⟩ := earlier_radius r hj hk hr hv' (zero_le_one.trans hN) u ht'
    exact ⟨y,hy,hy'.trans hu'⟩

end EarlyTests
end Critical.Seed
