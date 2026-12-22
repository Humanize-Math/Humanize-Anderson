import Critical.LinearHeld
import Critical.ReadoutPairs

/-! Two increasing terminal indices and two radii. Use the same
piecewise transport estimate for the actual pair comparison and for
the measurement at an individual cutoff. The latter is recovered on
the diagonal of the product filter. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

private theorem chain_increase {x y A B : ℝ} (h : Secant.Chain x y 0 A A) (hl : A ≤ B) :
    Secant.Chain x y 0 B B := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  refine ⟨k,z,f,θ,e,hx,hy,ht,he.trans hl,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hp i hi
  obtain ⟨D,hd,hm⟩ := hf.diff
  refine ⟨hθ,⟨hf.cont,hf.lip,D,hd,?_⟩,hj⟩
  filter_upwards [hm] with t ht
  exact fun hi => (ht hi).trans (mul_le_mul_of_nonneg_left hl hθ)

private def Converts (K N σ e : ℝ) : Prop :=
  ∀ x y : ℝ, Secant.Held x y K N σ → ∀ u : ℝ, e/8 ≤ u → Secant.Chain x y 0 u u

private theorem converts_eventually {K σ c : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hc : c ≤ σ) :
    ∀ᶠ j in atTop, Converts K (scale j) σ (Real.exp (-2*c*scale j)) := by
  have hh := (scale_exp_tendsto (show 0 < 2*σ by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))
  filter_upwards [hh,Secant.held_eventually (F := ℝ) hK hσ] with j hj ht
  intro x y he u hu
  apply chain_increase (ht _ _ he)
  refine le_trans ?_ hu
  calc
    _ = Real.exp (-(2*σ)*scale j) * Real.exp (-(2*σ)*scale j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ 1/8 * Real.exp (-2*c*scale j) := by
      refine mul_le_mul hj.le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (scale_pos j).le
    _ = _ := by ring

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (b : PairDirections)

/-- The mean is evaluated at measurement index l in the record at
cutoff k. N is the length of the lower of the two scales. -/
def HeldCross (p z : ℕ → Record.Box) (k l : ℕ) (α K N σ : ℝ) : Prop :=
  let r := q.point k (z k)
  let F := b.mean l r.i r.G
  let m := b.align k (p k) (z k)
  let t := b.β * scale l
  MassSlope F t (scale k) α m r.c ∧
  Secant.Held (signedMean t F m) ((p l).reading (q.M l)) K N σ ∧
  Secant.Held (signedMean t F r.c) ((z l).reading (q.M l)) K N σ

def HeldPairStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ c σ : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let α := A/4 * scale j ^ (-ρ)
  let e := Real.exp (-2*c*scale j)
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |b.align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.HeldCross b p z (j+1) j α A (scale j) σ ∧
    q.HeldCross b p z (j+1) (j+1) α A (scale j) σ) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let r := q.point j (z j)
    let m := b.align j (p j) (z j)
    ∃ hm : |m| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { r with c := m, mass := hm }
      RealAxis.PhysicalMesh φ W ((q.point j (p j)).law φ W) (a.law φ W) (e/2) ∧
      q.HeldCross b p z j j α A (scale j) σ)

/-- The rate σ of the held coordinates is uniform in the window.
The speed constant and the rate of the mesh comparison can vary. -/
structure JointPaths : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ c : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧ c ≤ σ ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.HeldPairStep φ W b p z j A δ ρ κ c σ

variable {q φ W u b}

private theorem HeldCross.cross {p z : ℕ → Record.Box} {k l : ℕ} {α K N σ e v : ℝ}
    (h : q.HeldCross b p z k l α K N σ) (hc : Converts K N σ e) (hv : e/8 ≤ v/4) :
    q.Cross b p z k l α v := by
  obtain ⟨hs,hx,hy⟩ := h
  exact ⟨hs,hc _ _ hx _ hv,hc _ _ hy _ hv⟩

private theorem HeldPairStep.step {p z : ℕ → Record.Box} {j : ℕ} {A δ ρ κ c σ : ℝ}
    (h : q.HeldPairStep φ W b p z j A δ ρ κ c σ)
    (hc : Converts A (scale j) σ (Real.exp (-2*c*scale j))) :
    q.PairStep φ W b p z j A δ ρ κ c := by
  obtain ⟨hr,hu,hl⟩ := h
  refine ⟨hr,fun hh => ?_,fun hh => ?_⟩
  · obtain ⟨hm,hx,hy⟩ := hu hh
    have hv : Real.exp (-2*c*scale j)/8 ≤ Real.exp (-2*c*scale j)/4 := by
      linarith only [Real.exp_pos (-2*c*scale j)]
    exact ⟨hm,hx.cross hc hv,hy.cross hc hv⟩
  · obtain ⟨hm,hmesh,hd⟩ := hl hh
    exact ⟨hm,hmesh,hd.cross hc (by exact le_of_eq (by ring))⟩

theorem JointPaths.twoPaths (h : q.JointPaths φ W u b) : q.TwoPaths φ W u := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,b,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,hs,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,?_⟩
  filter_upwards [hh,converts_eventually hA hσ hs] with j hj ht
  filter_upwards [hj] with t h₁
  exact fun a a' ha ha' => (h₁ a a' ha ha').step ht

theorem JointPaths.diagonal (h : q.JointPaths φ W u b) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R → ∃ A : ℝ, 1 ≤ A ∧
      ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
        let z := q.record i ((q.plan i).base + i.width*a) j
        let r := q.point j z
        Secant.Held (signedMean (b.β*scale j) (b.mean j r.i r.G) r.c)
          (z.reading (q.M j)) A (scale j) σ := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,c,hA,_,_,_,_,_,hh⟩ := hp R hR
  refine ⟨A,hA,?_⟩
  filter_upwards [hh] with j hj
  have hd : Tendsto (fun i : Cutoff => (i,i)) (Cutoff.approach u)
      (Cutoff.approach u ×ˢ Cutoff.approach u) := tendsto_id.prodMk tendsto_id
  filter_upwards [hd.eventually hj] with i hi
  intro a ha
  obtain ⟨_,_,hl⟩ := hi a a ha ha
  obtain ⟨_,_,_,_,hy⟩ := hl (by
    simp only [Scheme.Coordinates.Y,Secant.weight,sub_self,abs_zero,norm_zero,mul_zero,add_zero]
    exact (Real.exp_pos _).le)
  exact hy

end Critical.Trajectory.Chart
