import PaperAlignment.ShapeBoundedWindow

/-! Shape comparison requires only inclusion of nonzero cluster laws,
and boundedness rather than convergence of the terminal clock. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


def BoundedComparison (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) : Prop :=
  ∀ m : ℝ, ∃ (i : ℕ → Cutoff) (x : ℕ → Frame) (c : ℕ → ℝ),
    Tendsto i atTop (Cutoff.approach u) ∧ BoundedWindow x ∧
    Tendsto (fun n => Paper.BL.ld (physicalLaw φ W (i n) (atMass φ W (i n) m))
      ((x n).law ψ W (c n))) atTop (𝓝 0)

def Inclusion (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (v : ℝ) : Prop :=
  ∀ (x : ℕ → Frame) (c : ℕ → ℝ) (ν : Law),
    Window atTop v (fun n => (x n).i) (fun n => (x n).G) →
    Tendsto (fun n => (x n).law ψ W (c n)) atTop (𝓝 ν) →
    0 < score ν → ∃ t, ν = laws ψ W v t

theorem limit_inclusion (hl : Limit ψ W u (laws ψ W u)) : Inclusion ψ W u :=
  fun x c _ hw ht hp => matched_mass (p := x) (c := c) hl hp hw ht

theorem BoundedComparison.comparison (h : BoundedComparison φ ψ W u) :
    Comparison φ ψ W u (u+correction φ-correction ψ) := by
  intro m
  obtain ⟨i,x,c,hi,hx,hd⟩ := h m
  exact ⟨i,x,c,hi,hx.corrected (c := c) hi hd,hd⟩

theorem bounded_iff :
    BoundedComparison φ ψ W u ↔ Comparison φ ψ W u (u+correction φ-correction ψ) := by
  refine ⟨BoundedComparison.comparison,?_⟩
  intro h m
  obtain ⟨i,x,c,hi,hx,hd⟩ := h m
  refine ⟨i,x,c,hi,⟨hx.cutoff,hx.size,?_⟩,hd⟩
  let v := u+correction φ-correction ψ
  refine ⟨1+|v|,?_⟩
  have hh := hx.reciprocal.abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change |error v (x n).i (x n).G| < 1 at hn
  rw [show error 0 (x n).i (x n).G = error v (x n).i (x n).G + v by unfold error; ring]
  exact (abs_add_le ..).trans (add_le_add_right hn.le _)

theorem cluster_match {v : ℝ} (hl : Inclusion ψ W v) (hc : Comparison φ ψ W u v) :
    laws φ W u = laws ψ W v := by
  obtain ⟨j,hj,hj'⟩ := ((instruments (family φ W)).and (instruments (family ψ W))).exists
  have hν := (family φ W u).windowLimit
  apply align hν (family ψ W v).windowLimit (hj u) (hj' v)
  intro m
  obtain ⟨i,x,c,hi,hw,hd⟩ := hc m
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact hl x c _ hw (close_laws ((hν.weak m).comp ht) hd) (positive (hν.nonGaussian m))

theorem bounded_match {θ : ℝ} (hl : Inclusion ψ W (θ-correction ψ))
    (h : BoundedComparison φ ψ W (θ-correction φ)) :
    criticalLaw φ W θ = criticalLaw ψ W θ := by
  have hc := h.comparison
  rw [sub_add_cancel] at hc
  exact cluster_match hl hc

end Critical.Shape
