import Critical.OriginMaskProjection

/-! A differentiated insertion is paid for only on the active
cells. The height of the derivative may be large, since it is
multiplied by the volume and the activation probability. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ n : ℝ} {M Y : ℝ}

def secondQuad (T : Op) (f : I → H) (k : I) :=
  quadratic T (f (-k)) - 2*quadratic T (f 0) + quadratic T (f k)

theorem secondQuad_sum {J : Type} (s : Finset J) (V : J → Op) (f : I → H) (k : I) :
    secondQuad (∑ j ∈ s, V j) f k = ∑ j ∈ s, secondQuad (V j) f k := by
  simp only [secondQuad,quadratic,ContinuousLinearMap.sum_apply,sum_inner,
    Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem insertion_sum (b : Cover r) (Φ : Op) (q : C(UnitTorus,ℝ))
    (M t : ℝ) (f : I → H) (k : I) :
    secondQuad (Screen.correction M t Φ (Screen.multiplication q)) f k =
      ∑ i, ((M/t:ℝ):ℂ)*secondQuad (Screen.multiplication q) (cellMap b i Φ ∘ f) k := by
  simp only [secondQuad,cell_quadratic b Φ q,Function.comp_apply,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem insertion_estimate (z : Z)
    (ht : 0 < t) (hn : 0 < n) (hr : Real.sqrt t ≤ σ)
    (hs : 0 < σ) (hu : σ ≤ 1) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (ht' : a.S = σ^2) (hsym : ∀ i, squareSum (periodicFrequency 1 i) ≤ 128 → a.a.ω i ≤ 256)
    {d : Kinetic} {c : RealAxis.HeatSymbol} {η : ℝ} (hd : 0 < η) (hκ : 0 < κ)
    {p : Medium c d (σ^2) η} (hp : p.Transfer σ κ)
    (he : p.step.R = a.G z) (b : Cover (Real.sqrt t)) (q : C(UnitTorus,ℝ))
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hq : ∀ x, |q x| ≤ D)
    (hY : M/t*(4*D*(20000*volumeGreen η κ)^2*σ^6) = Y)
    (E : Fin b.n → Set Z) (hE : ∀ i, z ∉ E i → ∀ y, b.label y = i → q y = 0) :
    ‖secondQuad (Screen.correction M t (cutHeat ht hn) (Screen.multiplication q))
      (fun i => (waveAt a z i : H)) k‖ ≤
        ∑ i, (E i).indicator (fun _ => Y) z := by
  let T := Screen.multiplication q
  let f (i) := (waveAt a z i : H)
  rw [insertion_sum b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let A := cellMap b i (cutHeat ht hn)
  by_cases hz : z ∈ E i
  · rw [indicator_of_mem hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hg : planeLimit a z A (b.center i) σ (volumeGreen η κ) :=
      planeLimit_of_medium a hs hu hκ ht hn hr b i hd hp z he
    have hh := (hg.trio hs hu ht' (volumeGreen_nonneg hd κ) hk hsym).cost T
      (multiplier_cost q hD hq)
    rw [quadratic_turn,quadratic_turn] at hh
    exact (mul_le_mul_of_nonneg_left hh (div_nonneg hM ht.le)).trans_eq hY
  · have hb (l) : quadratic T (A (f l)) = 0 :=
      cell_null b i (cutHeat ht hn) q (hE i hz) (f l)
    rw [indicator_of_not_mem hz]
    change ‖((M/t:ℝ):ℂ)*secondQuad T (A ∘ f) k‖ ≤ 0
    simp only [secondQuad,Function.comp_apply,hb,mul_zero,sub_zero,add_zero,norm_zero,le_refl]

end Critical.Shield.Method.Vary.Gauge.Shot
