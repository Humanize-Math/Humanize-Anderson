import Critical.JointHeatMeasurable
import Critical.JointActivity
import Critical.JointBudget

/-! Only one terminal fourth moment is used for each mass. All the
intermediate heat-smoothed fourth moments and the mask energy in
the feedback argument follow from it and the rare row estimate. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass ContinuousMap InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

namespace Shield.Method
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {f : Z → UnitTorusL2} {H : ℝ} {β N τ n : ℝ} {s : Seed.Setup β}

structure TerminalFourth (μ : Measure Z) (f : Z → UnitTorusL2) (H : ℝ) : Prop where
  spatial : ∀ᵐ z ∂μ, Integrable (fun y => ‖f z y‖^4) (volume : Measure UnitTorus)
  random : Integrable (fun z => fourth (f z)) μ
  high : (∫ z, fourth (f z) ∂μ) ≤ H^2

theorem TerminalFourth.smooth (h : TerminalFourth μ f H) (hm : Measurable f)
    (r : Seed.Mesh s N τ) (hn : 0 < n) (k : ℕ) :
    TerminalFourth μ (fun z => smoothAt r hn k (f z)) H := by
  have hp := div_pos (r.pos (k+1)) (sq_pos_of_pos hn)
  have hc := Seed.χ_measurable (r.t (k+1))
  have hb := Seed.χ_range (r.t (k+1))
  have hi := h.spatial.mono fun z hz => Screen.CutHeat.fourth_contraction hp hc hb (f z) hz
  have he : Integrable (fun z => fourth (smoothAt r hn k (f z))) μ := by
    refine h.random.mono' ((Screen.CutHeat.continuous_fourth hp hc hb).measurable.comp
      hm).aestronglyMeasurable ?_
    filter_upwards [hi] with z hz
    rw [Real.norm_of_nonneg (by unfold fourth; exact integral_nonneg fun _ => by positivity :
      0 ≤ fourth (smoothAt r hn k (f z)))]
    exact hz.2
  exact ⟨hi.mono (fun _ hz => hz.1),he,(integral_mono_ae he h.random
    (hi.mono (fun _ hz => hz.2))).trans h.high⟩

end Shield.Method

namespace Trajectory.Chart
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

def MassRows (x α S a : ℝ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  (∀ c ∈ uIoo x p.c, Alarm.Numbers W φ m (q.L+1) B (scale j) p.i c y hg ∧
    TerminalFourth (supply P) (h.u c) (K^2*S^a)) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |K⁻¹^2 * (∫ z, ‖h.u c z‖^2 ∂(supply P)) - w| ≤ α*w/2 ∧
    ∀ᶠ v : ℝ in 𝓝[≠] c, m.RowControl W φ p.i (mesh j p.i hr) hn hg c v S a

theorem moments_of_rows {x α S a : ℝ} (hx : |x| ≤ q.L*Real.exp (2*N))
    (hb : 0 < B) (hi : p.i.length ≤ 2*scale j)
    (ht : 1 + Real.log (8*(q.L+1+B+1))/2 ≤ d.s.β*scale j/20)
    (hy : |p.i.y*Real.sqrt p.G.det/N-1| ≤ 2*d.s.β/1000)
    (ha : 0 ≤ a) (hs : 1 ≤ S) (hN : S ≤ scale j) (hs' : 4 ≤ d.s.β*S)
    (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B) (hp : Seed.Principal p.kinetic)
    (good : s.setup.Good (scale j) ⌊p.i.length⌋₊) (norms : Collar.normalized m)
    (hm : q.MassRows φ W d B s m mesh p j hr hn h x α S a) :
    q.MassMoments φ W d B s m mesh p j hr hn h x α S (d.s.β/4) a := by
  have hi' : uIoo x p.c =ᵐ[(volume : Measure ℝ)] uIcc x p.c := Ioo_ae_eq_Icc
  have hs₀ := zero_lt_one.trans_le hs
  have hk : 0 < (d.s.data j).K := by
    rw [d.s.K_formula,sub_pos,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (sq_pos_of_pos (d.s.hd j))
  obtain ⟨h₁,h₂⟩ := hm
  filter_upwards [hi',h₂] with c hc hm
  intro hcx
  have hc' : c ∈ uIoo x p.c := Eq.mpr hc hcx
  obtain ⟨hv,hr'⟩ := hm hc'
  refine ⟨hv,?_⟩
  have he : uIoo x p.c ∈ 𝓝[≠] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc')
  filter_upwards [hr',self_mem_nhdsWithin,he] with v hv hne hvx
  change v ≠ c at hne
  have hv₀ := abs_pos.mpr (sub_ne_zero.mpr hne)
  intro k hk'
  let r := mesh j p.i hr
  have ht₀ := r.pos (k+1)
  obtain ⟨ac,uc⟩ := h₁ c hc'
  obtain ⟨av,uv⟩ := h₁ v hvx
  have hc₁ := uc.smooth (h.measurable_u c) r hn k
  have hv₁ := uv.smooth (h.measurable_u v) r hn k
  have he' := m.energy_of_rows W φ p.i r hn (matrixCube_of_upper p.symm p.cube)
    (add_nonneg q.hL zero_le_one) hb hi ht hy ha hs hN hs' fit hp good norms
    (open_mass p hx hcx).le (open_mass p hx (uIoo_subset_uIcc _ _ hvx)).le
    ac av hv k (Finset.mem_range.mp hk')
  refine ⟨?_,?_,hc₁.spatial,hv₁.spatial,he'.1,hc₁.random,hv₁.random,he'.2,
    hc₁.high,hv₁.high⟩
  · exact mul_pos (mul_pos ht₀ (mul_pos (Real.rpow_pos_of_pos hs₀ _)
      (Real.exp_pos _))) hv₀
  · exact mul_pos (sq_pos_of_pos hk) (Real.rpow_pos_of_pos hs₀ _)

end Trajectory.Chart
end Critical
