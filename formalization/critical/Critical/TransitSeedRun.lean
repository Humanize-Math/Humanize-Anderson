import Critical.TransitSeedOpening

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedRunInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The gap certificate can be stopped at any earlier physical time.
Its spectral threshold then depends on that time. -/
def Flow.prefixRun {τ n : ℝ} {a : Mesh q.setup N τ}
    (f : Flow Z a n) (b : Sample Z) (ω : Z)
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (hp : Principal b.ref) (hc : τ*‖b.V ω‖ ≤ 1/8)
    (hg : q.setup.Good N n) (hb : f.Geometry b ω (matrixHeat G hG))
    (hk : k ≤ a.k)
    (ht : Real.exp (-v*N)^2 ≤ (1+10*q.δ/2)*a.t k) :
    Run (f.layer b) ω k (Real.exp (2*v*N)) q.δ q.setup.potential where
  τ := τ
  time := (a.pos 0).trans_eq a.start
  a := matrixHeat G hG
  positive := mul_pos (by norm_num) q.pos
  small := q.small
  reference := hG.upper
  principal := hp
  clipped := hc
  join _ _ := rfl
  amplitude _ _ := q.amp
  times j hj := by rw [Flow.time]; exact a.drift j (hj.trans_le hk)
  unit j hj := by rw [Flow.time]; exact a.unit j (hj.trans hk)
  n := n
  large := hg.2.1
  error := hg.2.2
  heatTime _ _ := rfl
  inner j _ := (f.dose j).inner
  outer j _ := (f.dose j).outer
  geometry j hj := hb j (hj.trans_le hk)
  final := by
    rw [Flow.time,div_le_iff₀ (a.pos k),← div_le_iff₀' (Real.exp_pos _),div_eq_mul_inv,
      ← Real.exp_neg,show Real.exp (-(2*v*N)) = Real.exp (-v*N)^2 by
        rw [sq,← Real.exp_add]; congr 1; ring]
    refine (mul_le_mul_of_nonneg_left ht q.pos.le).trans ?_
    rw [← mul_assoc]
    have hs : q.δ ≤ 1/2 ∧ 1+10*q.δ/2 ≤ 2 :=
      ⟨by linarith only [q.small],by linarith only [q.small]⟩
    exact mul_le_of_le_one_left (a.pos k).le (by nlinarith [q.pos])
  fixed _ _ := rfl
  budget := by
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_
      ((a.pos 0).trans_eq a.start).le) _) (f.budget b)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun j _ _ => div_nonneg
        (mul_nonneg (by norm_num) (f.layer b j).amplitude) (f.layer b j).time.le)

structure Subtests (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (i : Cutoff) (x : ℝ) (b : Sample Z) (a : RealAxis.HeatSymbol)
    (r : Mesh q.setup N τ) (hn : 0 < (n:ℝ))
    (p : Paint Z) (k : ℕ) (v : ℝ) : Prop where
  boxes : ∀ ω, (p.flow r hn).Geometry b ω a
  sites : ∀ j < k, Earlier μ q i x r j
    ((p.flow r hn).layer b j) ((p.masks r).cell j)
  stop : k ≤ r.k
  time : r.t k ≤ Real.exp (-v*N)^2
  bound : Real.exp (-v*N)^2 ≤ (1+10*q.δ/2)*r.t k
  long : β ≤ v

theorem prefix_radius {t : ℝ} (r : Mesh q.setup N t) {j m : ℕ} (hj : j < m) (hm : m ≤ r.k)
    (hr : r.t m ≤ Real.exp (-v*N)^2) (hv : β ≤ v) (hN : 0 ≤ N)
    (a : ActiveRadius β N) (ha : a.w^2 = r.t (j+1)) :
    ∃ y : ActiveRadius v N, y.w^2 = r.t (j+1) ∧ y.p = a.p := by
  have hw : a.w ≤ Real.exp (-v*N) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    exact ha.trans_le ((r.increasing hj hm).trans hr)
  have he := mul_le_mul_of_nonneg_right hv hN
  refine ⟨{ a with
    defect := a.defect.trans (by linarith only [hv])
    radius := ⟨a.radius.1,hw⟩
    location := le_trans (by linarith only [he]) a.location },ha,rfl⟩

namespace Subtests
variable (z : Subtests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p k v)
    (h : Opening φ W q L B N i n τ)
    (hv : q.setup.potential/τ ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000)

include z h hv hp hm hx in
theorem comparisons {t : ℝ} (hj : j < k) (ht : t ∈ Icc (0:ℝ) 1) :
    let l := (p.flow r hn).layer (sample φ W B i c d) j
    let ν := (normalProduct P : Measure (Ω × ℝ))
    q.setup.loss.Comparison v N (r.t (j+1))
      (traceMean ν ((l.layer ν).level.Y N)) (siteMean ν (l.layer ν).level.R) t := by
  have hN : 1 ≤ N := by linarith only [h.good.1.2.1]
  have hp' := zero_le_one.trans hN
  have hj' := hj.trans_le z.stop
  obtain ⟨u,a,e,s,hu,hs,hc,he⟩ := ((z.sites j hj).unit hp').comparison
    (L := (p.flow r hn).layer (sample φ W B i c d)) hj' ht hN rfl rfl
    h.bottom
    (fun ω => ⟨(p.flow r hn).run _ ω hp (h.clipped hm d ω) h.good (z.boxes ω),hv⟩)
    (h.active r j hj' hx)
  obtain ⟨w,hw,hp''⟩ := prefix_radius r hj z.stop z.time z.long hp' u hu
  exact ⟨w,a,e,s,hw,hs.trans_eq hp''.symm,hc,he⟩

end Subtests
end Critical.Seed
