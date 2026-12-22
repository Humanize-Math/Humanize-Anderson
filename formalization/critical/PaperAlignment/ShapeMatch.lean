import PaperAlignment.ShapeCenter
import PaperAlignment.VaryEndpointLimit
import PaperAlignment.BoundedMetric

/-! Part II §17.4. Varying final bare parameters may depend on the input
mass. Escape rules out unbounded displacements. Only a subsequential
limit is needed to align the two entire centered families. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open VaryEndpoint
variable {u v : ℝ} {ν ρ : ℝ → Law}

theorem shift_zero (hν : WindowLimit φ W u ν) (hρ : WindowLimit ψ W v ρ)
    {b : ℝ} (h : ∀ m, ν m = ρ (b+m)) : b = 0 := by
  obtain ⟨_,h₁⟩ := centered hν
  obtain ⟨hp,h₂⟩ := centered hρ
  have hc := center_affine hp b zero_lt_one
  have he : (fun x => (score ∘ ρ) (b + 1*x)) = score ∘ ν := by
    funext x
    simp only [one_mul,Function.comp_apply,h]
  rw [he,h₁,h₂,div_one,zero_sub] at hc
  exact neg_eq_zero.mp hc.symm

def Reads (I : ℕ → Law → ℝ) (ν : ℝ → Law) : Prop :=
  ∀ x y, Tendsto (fun n => I n (ν y) - I n (ν x)) atTop (𝓝 (y-x))

theorem align (hν : WindowLimit φ W u ν) (hρ : WindowLimit ψ W v ρ)
    {I : ℕ → Law → ℝ} (rν : Reads I ν) (rρ : Reads I ρ)
    (overlap : ∀ m, ∃ t, ν m = ρ t) : ν = ρ := by
  choose T hT using overlap
  have he (m : ℝ) : ν m = ρ (T 0 + m) := by
    have hu := rν 0 m
    rw [sub_zero] at hu
    simp only [hT] at hu
    have ht := tendsto_nhds_unique hu (rρ (T 0) (T m))
    rw [hT m,show T 0 + m = T m by linarith only [ht]]
  have hz := shift_zero hν hρ he
  funext m
  simpa only [hz,zero_add] using he m

theorem window_subsequence {p : ℕ → Frame}
    (hw : Window atTop u (fun n => (p n).i) (fun n => (p n).G))
    {τ : ℕ → ℕ} (ht : StrictMono τ) :
    Window atTop u (fun n => (p (τ n)).i) (fun n => (p (τ n)).G) := by
  obtain ⟨C,hC⟩ := hw.size
  exact ⟨hw.cutoff.comp ht.tendsto_atTop,ht.tendsto_atTop.eventually hw.symmetric,
    ⟨C,ht.tendsto_atTop.eventually hC⟩,hw.reciprocal.comp ht.tendsto_atTop⟩

theorem matched_mass (hl : Limit ψ W v ρ) {μ : Law} (hμ : 0 < score μ)
    {p : ℕ → Frame} {c : ℕ → ℝ}
    (hw : Window atTop v (fun n => (p n).i) (fun n => (p n).G))
    (ht : Tendsto (fun n => (p n).law ψ W (c n)) atTop (𝓝 μ)) :
    ∃ t, μ = ρ t := by
  let a := fun n => (c n - (p n).referenceMass ψ W) / (p n).i.width
  have hn : ¬Tendsto (fun n => |a n|) atTop atTop := by
    intro hd
    exact hμ.ne (tendsto_nhds_unique (hl.escape (p := p) (c := c) hw hd)
      ((score_cont.tendsto _).comp ht))
  rw [tendsto_atTop,not_forall] at hn
  obtain ⟨R,hR⟩ := hn
  have hf : ∃ᶠ n in atTop, a n ∈ Set.Icc (-R) R := by
    exact (show ∃ᶠ n in atTop, ¬ R ≤ |a n| from by
      simpa only [Filter.Frequently,not_not] using hR).mono fun n h => abs_le.mp (le_of_not_ge h)
  obtain ⟨t,_,τ,hτ,ha⟩ := isCompact_Icc.tendsto_subseq' hf
  exact ⟨t,tendsto_nhds_unique (ht.comp hτ.tendsto_atTop)
    (hl.moving (p := p ∘ τ) (c := c ∘ τ) (window_subsequence hw hτ) ha)⟩

theorem close_laws {x y : ℕ → Law} {μ : Law} (hx : Tendsto x atTop (𝓝 μ))
    (hd : Tendsto (fun n => Paper.BL.ld (x n) (y n)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 μ) := by
  let e := Paper.BL.homeo (Z := Fourier)
  have he := (e.symm.continuous.tendsto _).comp hx
  have ht : Tendsto (e.symm ∘ y) atTop (𝓝 (e.symm μ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
    · exact .of_forall fun n => (dist_triangle _ (e.symm (x n)) _).trans_eq
        (congrArg (fun z => z + dist (e.symm (x n)) (e.symm μ))
          (dist_comm _ (e.symm (x n))))
    · simpa only [zero_add] using hd.add (tendsto_iff_dist_tendsto_zero.mp he)
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using (e.continuous.tendsto _).comp ht

/-- A finite-cutoff comparison. No limit law occurs in this predicate. -/
def Comparison (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u v : ℝ) : Prop :=
  ∀ m : ℝ, ∃ (i : ℕ → Cutoff) (p : ℕ → Frame) (c : ℕ → ℝ),
    Tendsto i atTop (Cutoff.approach u) ∧
    Window atTop v (fun n => (p n).i) (fun n => (p n).G) ∧
    Tendsto (fun n => Paper.BL.ld (physicalLaw φ W (i n) (atMass φ W (i n) m))
      ((p n).law ψ W (c n))) atTop (𝓝 0)

theorem comparison_equal (hν : WindowLimit φ W u ν) (hρ : WindowLimit ψ W v ρ)
    {I : ℕ → Law → ℝ} (rν : Reads I ν) (rρ : Reads I ρ)
    (hl : Limit ψ W v ρ) (hc : Comparison φ ψ W u v) : ν = ρ := by
  apply align hν hρ rν rρ
  intro m
  obtain ⟨i,p,c,hi,hw,hd⟩ := hc m
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact matched_mass hl (positive (hν.nonGaussian m)) (p := p) (c := c) hw
    (close_laws ((hν.weak m).comp ht) hd)

end Critical.Shape
