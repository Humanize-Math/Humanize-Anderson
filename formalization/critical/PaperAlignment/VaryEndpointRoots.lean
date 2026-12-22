import PaperAlignment.VaryEndpointTuned
import PaperAlignment.VaryEndpointUniform

/-! Compact approximants carrying the simultaneous probabilistic
qualification required by the short-test estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointDyadicRootFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}




def Rooted (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J T D α : ℝ) (r : Rules) (k : ℕ) (f : VaryEndpoint.Frame) (z : ℝ) : Prop :=
  ∀ j, k ≤ j → j < f.i.last →
    ∃ w : Record.Box, Allowed W φ m B J T (scale j) (w.point j 2 (by norm_num)) ∧
      Tuned r (atOrigin f) (scale j) (w.point j 2 (by norm_num)) ∧
      dist (lawHomeo.symm (f.law φ W z)) (coarse φ W j w) ≤ D*Real.exp (-α*scale j)

variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
theorem rooted_bands (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hb : 0 < α) (ha : 20*α ≤ 1) (hT : 5*b.B ≤ T)
    (hl : LensWindow W φ m B J b.B α r)
    (h : ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k, p.Control J A H r) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ I : Shooting.Interval, I.1 < I.2 ∧
      ∀ z ∈ Shooting.points I, Rooted φ W m B J T D α r k (x n) z := by
  obtain ⟨C,hC,hL⟩ := hl
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((Walk.shadow_vertex hb ha hC hL).and (selected_tuned W φ m r B J H))
  refine ⟨2*(C+33*r.K),by linarith only [r.size,hC],?_⟩
  filter_upwards [h,eventually_ge_atTop j₀] with k hk hkj
  filter_upwards [hk,hw.width b] with n hn hi
  obtain ⟨p,hp⟩ := hn
  let v := p.plan A
  let S : Shooting.Strips v.B v.F v.I v.k := hp.strips
  let I := Shooting.nested v.B v.F v.I v.k
  have hI : Shooting.Admissible v.B v.F v.I v.k I := S.admissible _ le_rfl
  have hlt : I.1 < I.2 := by
    apply hI.band.ordered.lt_of_ne
    intro he
    have hleft := hI.band.left
    rw [he,hI.band.right] at hleft
    linarith only [hleft,S.pos]
  refine ⟨I,hlt,?_⟩
  intro z hz j hj hl'
  have hs : v.Safe z := ⟨hI.sub hz,fun i hi => hI.earlier i hi z hz⟩
  obtain ⟨hbound,hmark⟩ := h₀ j (hkj.trans hj)
  obtain ⟨w,he,ha',ht⟩ := hmark p hp hT hj hl' z hs
  refine ⟨w,ha',ht,?_⟩
  rw [he]
  exact hbound p hp hj hl' z hs ((x n).inside (hi z hs.1))

theorem Rooted.verified {D : ℝ} {z : ℝ}
    (h : Rooted φ W m B J T D α r k f z) :
    Verified φ W m B J T D α k f z := by
  intro j hj hl
  obtain ⟨w,ha,_,hd⟩ := h j hj hl
  exact ⟨w,ha,hd⟩

def TunedLimit (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J T α u : ℝ) (r : Rules) (ν : Law) : Prop :=
  ∀ᶠ j in atTop, ∃ w : Record.Box,
    let p := w.point j 2 (by norm_num)
    Allowed W φ m B J T (scale j) p ∧
    matrixCube p.G (4*r.accumulated/scale j) ∧
    |couplingClock (p.i.y*Real.sqrt p.G.det) - scale j - u| ≤
      (clockCost r.accumulated r.δ+1) * scale j^(-r.δ) ∧
    dist (lawHomeo.symm ν) (coarse φ W j w) ≤ Real.exp (-(α/2)*scale j)

theorem Rooted.limit {D : ℝ} {ν : Law} {c : ι → ℝ} [l.NeBot]
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (ha : 0 < α) (hv : ∀ᶠ n in l, Rooted φ W m B J T D α r k (x n) (c n))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) l (𝓝 ν)) :
    TunedLimit φ W m B J T α u r ν := by
  have hl := MatrixStart.last hw
  have he := (scale_exp_tendsto (half_pos ha)).const_mul D
  rw [mul_zero] at he
  have ht := (lawHomeo.symm.continuous.tendsto ν).comp hν
  have hξ : Tendsto (fun n => atOrigin (x n)) l (𝓝 u) := VaryEndpoint.Window.deviation hw
  filter_upwards [eventually_ge_atTop k,he.eventually (ge_mem_nhds (half_pos zero_lt_one))]
    with j hj hj'
  let ε := Real.exp (-(α/2)*scale j)
  have he' : ∀ᶠ n in l, |atOrigin (x n) - u| ≤ scale j^(-r.δ) := by
    have hh := (hξ.sub_const u).abs
    rw [sub_self,abs_zero] at hh
    exact hh.eventually (ge_mem_nhds (Real.rpow_pos_of_pos (scale_pos j) _))
  obtain ⟨n,hn,hs,hh',hh⟩ := (hv.and ((hl.eventually (eventually_gt_atTop j)).and
    (he'.and (Metric.tendsto_nhds.mp ht _ (half_pos (Real.exp_pos (-(α/2)*scale j))))))).exists
  obtain ⟨w,hw,⟨hg,hc⟩,hd⟩ := hn j hj hs
  refine ⟨w,hw,hg,?_,?_⟩
  · rw [add_mul,one_mul]
    exact (abs_sub_le _ (atOrigin (x n)) _).trans (add_le_add hc hh')
  have hu : D*Real.exp (-α*scale j) ≤ (1/2)*ε := by
    have hr : 0 < ε := Real.exp_pos _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hj' hr.le)
    unfold ε
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  refine (dist_triangle _ (lawHomeo.symm ((x n).law φ W (c n))) _).trans ?_
  rw [dist_comm]
  change dist (lawHomeo.symm ((x n).law φ W (c n))) (lawHomeo.symm ν) < ε/2 at hh
  change _ ≤ ε
  linarith only [hh,hd,hu]

end Critical.Shield.Method.Vary.MatrixStart
