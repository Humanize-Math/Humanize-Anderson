import Critical.Intervals
import Critical.Secant
import Critical.Endpoint

/-!
# Comparison on a pair of finite backward paths

The inputs are the finite part formula and short path oscillations, the
held and secant lifts, common-mass alignment and the constant-mode cost.
The slope error may have a different polynomial rate from the clock error.
-/

noncomputable section
namespace Critical
open Filter Topology
namespace Lifts
abbrev MatrixData := Coordinates.Kinetic

/-- Each endpoint supplies the finite, piecewise beta flow of §9,
including the errors of the lower expansion and of each switch.
The observation radius is kept fixed when the anchors vary. -/
def ClockRecord (x y B : ℝ) : Prop :=
  ∃ p q : TwoLoop.Endpoint,
    p.run.time p.run.n = q.run.time q.run.n ∧
    p.penalty + |p.physical - x| ≤ B/4 ∧ q.penalty + |q.physical - y| ≤ B/4 ∧
    |couplingClock (p.run.value p.run.n) - couplingClock (q.run.value q.run.n)| ≤ B/4 ∧
    |p.finite - q.finite| ≤ B/4

theorem ClockRecord.bound {x y B : ℝ} (h : ClockRecord x y B) : |x-y| ≤ B := by
  obtain ⟨p,q,hd,h₁,h₂,h₃,h₄⟩ := h
  exact p.compare q hd h₁ h₂ h₃ h₄

/-- Measurements at moving anchors, and the O(q) offsets in the
extraction of the kinetic coordinate. All matrices here are centered at I. -/
def MatrixRecord (x y : MatrixData) (B : ℝ) : Prop :=
  ∃ U V : MatrixData, ‖U-x‖ ≤ B/3 ∧ ‖V-y‖ ≤ B/3 ∧ ‖U-V‖ ≤ B/3

theorem MatrixRecord.bound {x y : MatrixData} {B : ℝ} (h : MatrixRecord x y B) :
    ‖x-y‖ ≤ B := by
  obtain ⟨U,V,h₁,h₂,h₃⟩ := h
  have ha := dist_triangle x U y
  have hb := dist_triangle U V y
  simp only [dist_eq_norm] at ha hb
  rw [norm_sub_rev U x] at h₁
  linarith only [ha,hb,h₁,h₂,h₃]

/-- Short path estimates including the final, possibly partial interval.
Extending the matrix by the centered identity beyond the terminal cutoff
allows a comparison of paths of unequal length. -/
def Trace (C η L y : ℝ) (j : ℕ) (x : ℝ) (G : MatrixData) : Prop :=
  2 ≤ x ∧ scale j ≤ L ∧ ∃ k ≥ j, ∃ (z : ℕ → ℝ) (g : ℕ → MatrixData),
    z j = couplingClock x - scale j ∧ z k = couplingClock y - L ∧
    g j = G ∧ (∀ i ≥ k, g i = 0) ∧
    ∀ i, j ≤ i → i < k →
      ClockRecord (z i) (z (i+1)) (C * scale i ^ (-η)) ∧
      MatrixRecord (g i) (g (i+1)) (C / scale i / 2)

variable {C η ρ κ c L y L' y' x x' : ℝ} {j : ℕ} {G G' : MatrixData}

theorem Trace.clock (h : Trace C η L y j x G) : Scheme.ClockStrips C η L y x j := by
  obtain ⟨hx,hL,k,hk,z,_,hz,hz',_,_,hh⟩ := h
  exact ⟨hx,hL,k,hk,z,hz,hz',fun i hi hi' => (hh i hi hi').1.bound⟩

theorem Trace.kinetic (h : Trace C η L y j x G) (hC : 0 < C) :
    ∃ k ≥ j, ∃ g : ℕ → MatrixData, g j = G ∧ (∀ i ≥ k, g i = 0) ∧
      ∀ i ≥ j, ‖g i - g (i+1)‖ ≤ C / scale i / 2 := by
  obtain ⟨_,_,k,hk,_,g,_,_,hg,hz,hh⟩ := h
  refine ⟨k,hk,g,hg,hz,?_⟩
  intro i hi
  rcases lt_or_ge i k with hu | hu
  · exact (hh i hi hu).2.bound
  · rw [hz i hu,hz (i+1) (hu.trans (Nat.le_succ i)),sub_zero,norm_zero]
    exact half_pos (div_pos hC (scale_pos i)) |>.le

theorem Trace.pair (h : Trace C η L y j x G) (h' : Trace C η L' y' j x' G')
    (hC : 0 < C) : Scheme.KineticStrips C ‖G'-G‖ j := by
  obtain ⟨k,hk,g,hg,hz,hh⟩ := h.kinetic hC
  obtain ⟨k',_,g',hg',hz',hh'⟩ := h'.kinetic hC
  refine ⟨max k k', hk.trans (le_max_left _ _), fun i => ‖g' i-g i‖,
    by simp only [hg,hg'], by simp only [hz _ (le_max_left k k'),hz' _ (le_max_right k k'),
      sub_zero,norm_zero],?_⟩
  intro i hi _
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show (g' i-g i)-(g' (i+1)-g (i+1)) = (g' i-g' (i+1))-(g i-g (i+1)) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hh' i hi) (hh i hi)).trans_eq (by ring))

/-- The measured mass function along a straight mass segment has slope
equal to H = L^(1/4) Δc, up to a relative error α. Alignment and scheme
changes contribute only the absolute error e. -/
def Reading (α e H V : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Secant.Piece f H (α*|H|) ∧ |V-(f 1 - f 0)| ≤ e

variable {α e H V W U d : ℝ}

theorem Reading.endmass (h : Reading α e H V) : |V-H| ≤ α*|H|+e := by
  obtain ⟨f,hf,he⟩ := h
  have hh := hf.bound
  rw [Real.norm_eq_abs] at hh
  linarith only [abs_sub_le V (f 1-f 0) H,hh,he]

theorem Reading.inverse (h : Reading α e H V) (hs : α ≤ 1/2) :
    |H| ≤ 2*(|V|+e) := by
  have hh := abs_sub_abs_le_abs_sub H V
  rw [abs_sub_comm] at hh
  linarith only [hh,h.endmass,mul_le_mul_of_nonneg_right hs (abs_nonneg H)]

/-- A single aligned physical difference H is used at both radii. -/
theorem intervalM (h : Reading α e H U) (h' : Reading α e H W)
    (ha : 0 ≤ α) (hs : α ≤ 1/2) (he : 0 ≤ e) :
    |U-W| ≤ 4*α*|W| + 4*e := by
  have hu := h'.endmass
  rw [abs_sub_comm] at hu
  linarith only [abs_sub_le U H W,h.endmass,hu,mul_le_mul_of_nonneg_left (h'.inverse hs) ha,
    mul_le_mul_of_nonneg_right hs he]

/-- Holding each expected mean through the strip and reading out at
d and d² at the common endpoint. -/
def Interface (α e V W : ℝ) : Prop :=
  ∃ U H : ℝ, |V-U| ≤ e ∧ Reading α e H U ∧ Reading α e H W

theorem Interface.bound (h : Interface α e V W) (ha : 0 ≤ α) (hs : α ≤ 1/2)
    (he : 0 ≤ e) : |V-W| ≤ 4*α*|W|+5*e := by
  obtain ⟨U,_,hm,h₁,h₂⟩ := h
  linarith only [abs_sub_le V U W,hm,intervalM h₁ h₂ ha hs he]

/-- Cost of the lift followed by translation of the constant Gaussian.
At L=N the factor 1/g grows as N^(1/2). -/
def Translation (N C α e V d : ℝ) : Prop :=
  ∃ δ : ℝ, Reading α e (N^(1/4:ℝ)*δ) V ∧ d ≤ e + C/2 * N^(1/2:ℝ)*|δ|

theorem Translation.TVM {N : ℝ} (h : Translation N C α e V d)
    (hN : 0 < N) (hC : 0 < C) (hs : α ≤ 1/2) :
    d ≤ (1+C*N^(1/4:ℝ))*e + C*N^(1/4:ℝ)*|V| := by
  obtain ⟨δ,hr,hd⟩ := h
  have hi := hr.inverse hs
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN _)] at hi
  rw [show (1/2:ℝ) = 1/4+1/4 by norm_num,Real.rpow_add hN] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hi (show 0 ≤ C*N^(1/4:ℝ) by positivity)]


structure Small (C ρ c : ℝ) (j : ℕ) : Prop where
  slope : C/4 * scale j ^ (-ρ) ≤ 1/2
  mass : 5 * Real.exp (-2*c*scale j) ≤ C * Real.exp (-c*scale j)
  law : (1+C*scale j^(1/4:ℝ)) * Real.exp (-2*c*scale j) ≤ C * Real.exp (-c*scale j)

theorem eventually_small (hC : 0 < C) (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ j in atTop, Small C ρ c j := by
  have hp := ((tendsto_rpow_neg_atTop hρ).comp scale_tendsto).const_mul (C/4)
  have he := (scale_exp_tendsto hc).const_mul 5
  have hl := (scale_exp_tendsto hc).add
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/4:ℝ) c hc).comp scale_tendsto).const_mul C)
  simp only [Function.comp_def,mul_zero,add_zero] at hp he hl
  filter_upwards [hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    he.eventually (gt_mem_nhds hC), hl.eventually (gt_mem_nhds hC)] with j hj hm hd
  refine ⟨hj.le,?_,?_⟩
  · rw [show -2*c*scale j = -c*scale j + -c*scale j by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm.le (Real.exp_pos _).le
  · rw [show -2*c*scale j = -c*scale j + -c*scale j by ring,Real.exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [add_mul,one_mul,mul_assoc]
    exact hd.le

/-- At a common dyadic index the sole comparison inputs are the four
lifted sides, the two readings on one aligned segment at 2N, and the
constant-mode cost on one segment at N. -/
structure Pair (C η ρ κ c : ℝ) (j : ℕ) (Y : ℕ → ℝ) (G : ℕ → MatrixData)
    (V : ℕ → ℝ) (d : ℝ) : Prop where
  lifts : Secant.Rectangle (scale j) (C * scale j ^ (-η) / 2)
    (C * Real.exp (-4 * κ * scale j) / 8) (Y j) (Y (j+1)) (G j) (G (j+1))
  interface : Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ * scale j / 2) →
    Interface (C/4 * scale j ^ (-ρ)) (Real.exp (-2*c*scale j)) (V j) (V (j+1))
  translate : Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ * scale j / 2) →
    Translation (scale j) C (C/4 * scale j ^ (-ρ)) (Real.exp (-2*c*scale j)) (V j) d

theorem Pair.step {Y V : ℕ → ℝ} {g : ℕ → MatrixData}
    (h : Pair C η ρ κ c j Y g V d) (hC : 0 < C) (hκ : 0 < κ) (hs : Small C ρ c j) :
    Scheme.Step C η ρ κ c j Y (fun i => ‖g i‖) V d := by
  have hN := scale_pos j
  have hW (i : ℕ) (hi : j ≤ i) :
      Secant.weight (scale j) (Y i) (g i) ≤ weighted Y (fun i => ‖g i‖) i := by
    simp only [Secant.weight,weighted,abs_of_nonneg (norm_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (scale_mono hi) (norm_nonneg _))
  refine Secant.step hC (fun i => rfl) h.lifts ?_ ?_
  · intro ht
    have hu := h.interface (((hW _ (Nat.le_succ j)).trans ht.le).trans (Real.exp_le_exp.mpr
      (by linarith only [mul_pos hκ hN])))
    linarith only [hu.bound (by positivity) hs.slope (Real.exp_pos _).le,hs.mass]
  · intro ht
    have hu := h.translate (((hW _ le_rfl).trans ht.le).trans (Real.exp_le_exp.mpr
      (by linarith only [mul_pos hκ hN])))
    exact (hu.TVM hN hC hs.slope).trans (add_le_add hs.law le_rfl)

end Lifts

namespace Scheme
open Lifts

variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]

/-- The measured physical parameter stored at each scale. G is the
ten entries of the centered kinetic matrix in the maximum norm. -/
structure Records (K : Type*) [TopologicalSpace K] where
  y : ℕ → K → ℝ
  G : ℕ → K → MatrixData
  yc : ∀ j, Continuous (y j)
  gc : ∀ j, Continuous (G j)

def Records.coordinates (D : Records K) : Coordinates K where
  y := D.y
  gdist j p q := ‖D.G j q - D.G j p‖
  y_cont := D.yc
  g_cont j := (((D.gc j).comp continuous_snd).sub ((D.gc j).comp continuous_fst)).norm

variable (S : Scheme I K X)

/-- The path estimates before the two-point comparisons on full dyadic intervals. -/
def LiftComparison (L y : I → ℝ) (u : ℝ) : Prop :=
  Tendsto L S.cutoff atTop ∧
  Tendsto (fun i => Paths.terminalError (L i) (y i) u) S.cutoff (𝓝 0) ∧
  ∃ D : Records K,
  ∀ (i i' : ℕ → I) (a a' : ℕ → ℝ) (m m' : ℝ),
    Tendsto i atTop S.cutoff → Tendsto i' atTop S.cutoff →
    Tendsto a atTop (𝓝 m) → Tendsto a' atTop (𝓝 m') →
    ∃ C η ρ κ c : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let p := S.data (i n) (a n)
      let q := S.data (i' n) (a' n)
      Trace C η (L (i n)) (y (i n)) j (D.y j (p j)) (D.G j (p j)) ∧
      Trace C η (L (i' n)) (y (i' n)) j (D.y j (q j)) (D.G j (q j)) ∧
      Pair C η ρ κ c j (D.coordinates.Y p q) (fun k => D.G k (q k) - D.G k (p k))
        (S.delta p q) (dist (S.coarse j (p j)) (S.coarse j (q j)))

theorem comparison_of_lifts {L y : I → ℝ} {u : ℝ} (h : S.LiftComparison L y u) :
    S.IntervalComparison L y u := by
  obtain ⟨hl,hy,D,hh⟩ := h
  refine ⟨hl,hy,D.coordinates,?_⟩
  intro i i' a a' m m' hi hi' ha ha'
  obtain ⟨C,η,ρ,κ,c,hC,hη,hs,hρ,hκ,hc,hp⟩ := hh i i' a a' m m' hi hi' ha ha'
  refine ⟨C,η,ρ,κ,c,hC,hη,hs,hρ,hκ,hc,?_⟩
  filter_upwards [hp,eventually_small hC hρ hc] with j hj ht
  filter_upwards [hj] with n hn
  obtain ⟨hp',hq',hpair⟩ := hn
  exact ⟨hp'.clock,hq'.clock,hp'.pair hq' hC,hpair.step hC hκ ht⟩

theorem rigidity_of_lifts {L y : I → ℝ} {u : ℝ}
    (ha : S.IntervalApproximation) (hc : S.LiftComparison L y u) : S.Rigidity :=
  S.rigidity_of_strips ha (S.comparison_of_lifts hc)

end Scheme

end Critical
