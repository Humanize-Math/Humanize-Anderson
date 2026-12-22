import Critical.LoopTraceScale

/-! No component of the leading quadratic correction needs to
be supplied by the caller. The error constant is uniform in Q. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}

structure Probes (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (N δ C : ℝ) :
    Prop where
  size : ∀ d : I, squareSum (periodicFrequency 1 d) ≤ 128 →
    |read m ε τ Q d| ≤ C*N^(1/8:ℝ)
  trace : |(∑ i : Fin 4, read m ε τ Q (axis i)) - 1| ≤ C*N^(-δ)

theorem probes_at (hn : 4096 ≤ N) (hl : N ≤ L) (hx : 4*m.radius ≤ L)
    (hw : Window N ℓ) (hs : (ℓ^2)^2 ≤ N^(1/8:ℝ)) (hd : δ ≤ 1/100)
    (hQ : matrixCube Q (2/Real.sqrt N)) (hc : 0 ≤ C)
    (hf : Summable (covariance m L⁻¹)) (hb : (∑' k, covariance m L⁻¹ k) ≤ L^4*C) :
    Probes m L⁻¹ (L⁻¹^2*ℓ^2) Q N δ (3000000*C+(imageCost+1)+4*m.radius^2) := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have hL := hp.trans_le hl
  have ht := sq_pos_of_pos (zero_lt_one.trans_le hw.positive)
  have hr : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hu : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr])
  have hi := image_nonneg
  constructor
  · intro d h
    have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
    exact (read_all m hL ht hh hf hb h).trans (mul_le_mul
      (by linarith only [hi,hc,sq_nonneg m.radius]) hs (sq_nonneg _) (by positivity))
  · have hh := (read_delta m hL ht (by positivity) hu hQ hf hb).trans
      (error_small hn' hl hw.upper hd hs hc)
    have hz := flux_limit m hL hx ht (by linarith only [ht,hw.sizes (by linarith only [hn]) hl])
    refine (abs_sub_le _ (ℓ^2*torusWeight (pair m) L (ℓ^2)) _).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hw.mesh hn' hl hd)
      (show 0 ≤ imageCost+1 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (hw.ultraviolet hn' hd)
      (show 0 ≤ 4*m.radius^2 by positivity)
    linarith only [hh,hz,h₁,h₂]

theorem uniform_probes :
    ∃ C ≥ (0:ℝ), ∀ᶠ N in atTop, ∀ {M t δ : ℝ} {Q : KineticMatrix},
      N ≤ M → Window N (Real.exp (t+M)) →
      (Real.exp (t+M)^2)^2 ≤ N^(1/8:ℝ) → δ ≤ 1/100 →
      matrixCube Q (2/Real.sqrt N) → Probes m (Real.exp (-M)) (Real.exp (2*t)) Q N δ C := by
  obtain ⟨C,hc,h⟩ := covariance_bound m
  have hi := image_nonneg
  refine ⟨3000000*C+(imageCost+1)+4*m.radius^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (4*m.radius)] with N hn hx
  intro M t δ Q hm hw hs hd hQ
  have hp : N ≤ Real.exp M := by linarith only [hm,Real.add_one_le_exp M]
  obtain ⟨hf,hb⟩ := h (by linarith only [hp,hn]) (hx.trans hp)
  have hh := probes_at m hn hp (hx.trans hp) hw hs hd hQ hc hf hb
  rwa [← mul_pow,← Real.exp_neg,← Real.exp_add,show -M+(t+M)=t by ring,sq,
    ← Real.exp_add,← two_mul] at hh

end Critical.TwoLoop.Return.Difference
