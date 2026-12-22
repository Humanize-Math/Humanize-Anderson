import Critical.TransitSeedRun

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β N v L B c x : ℝ} {i : Cutoff} {q : Plan β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {d : Kinetic}


variable {τ : ℝ} {n : ℕ} {r : Mesh q.setup N τ}
    {hn : 0 < (n:ℝ)} {p : Paint (Ω × ℝ)}

variable {k j : ℕ}


def traceCap (q : Plan β) (v : ℝ) :=
  max 160000 (FinalTrace.allowance v q.setup.H)

namespace Subtests

variable (z : Subtests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p k v)
    (h : Opening φ W q L B N i n τ)
    (hv : q.setup.potential/τ ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000)
    (A : Ω × ℝ → Hamiltonian) (ha : ∀ ω, ∀ u : UnitTorusDomain,
      A ω u = d.D u + fixedMassPerturbation i.strength i.ε (c-1)
        (Resampling.field φ W i ω) (u:UnitTorusL2))


    (hr : q.setup.loss.Ready v N)

def layers : Insertions (normalProduct P : Measure (Ω × ℝ)) A N (traceCap q v) v where
  k := k
  cells := (p.flow r hn).cells
  layer := (p.flow r hn).layer (sample φ W B i c d)
  bad := changed φ W B i
  measurable := bad_measurable φ W B i
  rare := h.start.price
  initial := by
    refine ae_of_all _ fun ω hω => ?_
    have he : clampedPotential B i.strength i.ε (Resampling.field φ W i ω) =
        rawPotential i.strength i.ε (Resampling.field φ W i ω) :=
      not_ne_iff.mp hω
    rw [Flow.start]
    exact LinearMap.ext (fun u => by rw [Sample.apply,ha,agrees φ W i c d ω he]; rfl)
  H := q.setup.H
  D := Real.exp (2*v*N)
  hH := le_max_left _ _
  hD := (endpoint (q.beta.trans_le z.long) (by linarith only [h.good.1.2.1] : 0 < N) q.small).1
  last := le_rfl
  amplitude := le_max_right _ _
  δ := q.δ
  B := q.setup.potential
  aux := ⟨q.pos,q.setup.bound⟩
  prefactor := le_max_right _ _
  finish := ae_of_all _ fun ω =>
    ⟨(p.flow r hn).prefixRun _ ω hp (h.clipped hm d ω) h.good (z.boxes ω) z.stop z.bound⟩
  loss := q.setup.loss
  ready := hr
  count := (Nat.cast_le.mpr z.stop).trans r.count
  budget := fun _ hj _ ht => z.comparisons h hv hp hm hx hj ht

def distance {m : ℕ} {u σ F : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)
    (hσ' : σ⁻¹^2 ≤ Real.exp (4*N)) (hv' : β ≤ u)
    (hk : m ≤ k) (ht : r.t m ≤ Real.exp (-u*N)^2)
    (hcost : q.setup.loss.amount σ u N (traceCap q v * Real.exp (4*v*N)) ≤ F) :
    (z.layers h hv hp hm hx A ha hr).Prefix σ m F where
  pos := hσ
  stop := hk
  v := u
  hv := q.beta.trans_le hv'
  join _ _ _ := rfl
  loss := q.setup.loss
  count := (Nat.cast_le.mpr (hk.trans z.stop)).trans r.count
  small := hcost
  sites := by
    let a := z.layers h hv hp hm hx A ha hr
    intro l hl t h₀
    have hl' := hl.trans_le hk
    have hl'' := hl'.trans_le z.stop
    have hN : 1 ≤ N := by linarith only [h.good.1.2.1]
    refine (z.sites l hl').comparison (L := (p.flow r hn).layer (sample φ W B i c d))
      hσ hσ' (a.scalarCost l hσ hu) hl'' h₀ hN rfl rfl
      h.bottom ?_ ?_
    · intro ω
      exact ⟨(p.flow r hn).run _ ω hp (h.clipped hm d ω) h.good (z.boxes ω),hv⟩
    obtain ⟨w,ht',hu'⟩ := h.active r l hl'' hx
    obtain ⟨y,hy,hy'⟩ := prefix_radius r hl (hk.trans z.stop) ht hv' (zero_le_one.trans hN) w ht'
    exact ⟨y,hy,hy'.trans hu'⟩

end Subtests
end Critical.Seed
