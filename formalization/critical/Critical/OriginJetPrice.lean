import Critical.OriginJetScale

/-! Numerical derivative estimate at the first positive scale.
The quadratic defect pays the size of the residual wave twice. -/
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
open Outer
variable {x g p R V d s : ℝ} {i : Cutoff} {φ ψ : UnitTorusMollifier}

theorem Scale.ninth (h : Scale x 3 p) : Scale x 27 (p^9) := by
  have hh := h.sq.sq.sq.mul h
  convert hh using 1
  ring

theorem Scale.value (h : Scale x 3 p) (hx : 400 ≤ x) (hs : 0 < s) :
    Scale x 31 (400*p^9*s*(p/s)) := by
  have he := (h.ninth.mul h).times 400 (by norm_num) hx
  convert he using 1
  field_simp
  ring

theorem Scale.mass (h : Scale x 3 (s/i.ε^2)) (hg : Scale x (-49) g)
    {A : ℝ} (hA : Scale x 1 A) (hs : 0 < s)
    (hd : |d-1| ≤ A*g^2/i.ε^2) :
    Scale x (-94) (s*|d-1|) := by
  refine ((hA.mul hg.sq).mul h).shrink (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left hd hs.le).trans_eq (by ring)

theorem Scale.amplitude (h : Scale x 3 (s/i.ε^2)) (hg : Scale x (-49) g) :
    Scale x (-92) (amplitudeSq i s g) := by
  convert hg.sq.mul h.sq using 1
  unfold amplitudeSq
  ring

theorem Scale.first (h : Scale x 3 (s/i.ε^2)) (hg : Scale x (-49) g)
    (hu : Real.sqrt (energyPrice ψ) ≤ x) :
    Scale x (-45) (s*jetCost ψ i g) := by
  have he := (hg.mul h).times _ (Real.sqrt_nonneg _) hu
  convert he using 1
  rw [jetCost,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hg.nn,
    Real.sqrt_div (by unfold energyPrice; positivity),
    show i.ε^4 = (i.ε^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  ring

theorem residual_size (hs : 0 < s) (hx : 1600 ≤ x)
    (hp : Scale x 3 p) (hv : Scale x (-45) V) (hd : Scale x (-94) (s*d))
    (ht : Scale x (-92) t) (hf : doubleFactor φ ≤ x) :
    Scale x (-62) (4*(400*p^9*s*defectPrice V (t^2/s) (doubleFactor φ*t/s) d)) := by
  have hy : 2 ≤ x := by linarith only [hx]
  have hw := (Scale.one hy).add hv (l:=1) (by decide) (by decide)
  have he := (hd.mul hw).times 4 (by norm_num) (by linarith only [hx])
  have hg := ht.times _ (by unfold doubleFactor waveFactor; positivity) hf
  have hu := (ht.sq.add he (l:=-91) (by decide) (by decide)).add hg
    (l:=-90) (by decide) (by decide)
  have hh := (hp.ninth.mul hu).times 1600 (by norm_num) hx
  convert hh using 1
  unfold defectPrice
  field_simp
  ring

def fieldCost (φ ψ : UnitTorusMollifier) (i : Cutoff) (s g c D p R h : ℝ) :=
  let T := amplitudeSq i s g
  let v := waveFactor φ*Real.sqrt T
  let B := 400*p^9*s
  fee s (jetCost ψ i g) (D/i.ε^2)
    (4*(B*defectPrice v (T^2/s) (doubleFactor φ*T/s) |c-1|))
    (Real.sqrt (noiseCost ψ)*Real.sqrt T/s*v) v (B*(p/s)) R h

theorem field_size {h : ℝ} (hs : 0 < s) (hx : 1600 ≤ x)
    (hD : Scale x 1 D) (hp : Scale x 3 p) (hu : Scale x 3 (s/i.ε^2))
    (hg : Scale x (-49) g) (hd : Scale x (-94) (s*|d-1|))
    (h₁ : waveFactor φ ≤ x) (h₂ : doubleFactor φ ≤ x)
    (h₃ : Real.sqrt (noiseCost ψ) ≤ x) (h₄ : Real.sqrt (energyPrice ψ) ≤ x)
    (hr : Scale x (-200) R) (hh : Scale x (-200) h) :
    Scale x (-105) (fieldCost φ ψ i s g d D p R h) := by
  have ht := hu.amplitude hg
  have hv := ht.root (by decide : (-92:ℤ) ≤ -46 + -46)
  have hw := hv.times _ (by unfold waveFactor; positivity) h₁
  have he := residual_size hs hx hp hw hd ht h₂
  refine jet_size hs hx (hu.first hg h₄) ?_ he ?_ hw
    (hp.value (by linarith only [hx]) hs) hr hh
  · convert hD.mul hu using 1
    ring
  · convert (hv.times _ (Real.sqrt_nonneg _) h₃).mul hw using 1
    field_simp

end Critical.Shield.Method.Vary.Gauge.Shot
