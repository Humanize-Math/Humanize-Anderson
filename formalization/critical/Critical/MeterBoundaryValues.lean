import Critical.MeterScanField

/-! Only an integer right boundary can change the grid. At such
a boundary it suffices to compare the unnormalised variance and
the ten Fourier differences on the two incoming faces. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalBoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}

def BoundaryValues (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    N ≤ A → M = (⌊A⌋₊:ℝ)+1 → M ≤ L → L ≤ 2*N →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
      |g.scanVar M x (-N/100)-v.scanVar M x (-N/100)| ≤ H ∧
      ∀ k l, |TwoLoop.Physical.diff (g.scanMean M x (-N/100)) k l -
        TwoLoop.Physical.diff (v.scanMean M x (-N/100)) k l| ≤ H

def ScreenDiff (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N → M ≤ (⌊A⌋₊:ℝ)+1 →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
    ∀ j < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc j →
      |v.observedClock x j (-N/100)-g.scanClock M x (-N/100)| ≤ H ∧
      ∀ k l, |v.observedMatrix x j (-N/100) k l-g.scanMatrix M x (-N/100) k l| ≤ H

variable {H : ℝ}

theorem BoundaryValues.readings (h : BoundaryValues W φ m B J R N H)
    (hH : 0 ≤ H) (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (hA : N ≤ A) (hl : A ≤ M) (hL : M ≤ L) (hu : L ≤ 2*N) (ht : M ≤ (⌊A⌋₊:ℝ)+1)
    (hx : Trajectory.Body.Safe β J M x) (hc : Through (v.sample x) P (-β*L) R)
    (hj : j < (v.sample x).r.k) (ha : -N/100 ∈ (v.sample x).r.arc j) :
    |g.scanVar M x (-N/100)-v.scanVar M x (-N/100)| ≤ H ∧
    ∀ k l, |g.scanMatrix M x (-N/100) k l-v.scanMatrix M x (-N/100) k l| ≤ 2*H := by
  by_cases he : ⌊M⌋₊ = ⌊A⌋₊
  · have hh := scan_same (v:=v) g hl he hj ha
    unfold scanVar scanMatrix scanMean
    simp only [hh,sub_self,abs_zero]
    exact ⟨hH,fun _ _ => by positivity⟩
  obtain ⟨hp,hd⟩ := h g v hA (floor_boundary hl ht v.pos.le he) hL hu hx hc
  exact ⟨hp,matrix_change hd _⟩

theorem lower_after_change {x y : ℝ} (hn : 0 < N) (hy : 1/(4*N) ≤ y)
    (hu : H ≤ 1/(8*N)) (h : |x-y| ≤ H) : 1/(8*N) ≤ x := by
  have he : 1/(4*N) = 2*(1/(8*N)) := by field_simp; ring
  linarith only [he,hy,hu,abs_le.mp h]

theorem boundary_discount (a : Rules) :
    ∀ᶠ N in atTop, let u := Real.exp (-(4*a.c*N))
      u ≤ 1/(8*N) ∧ 2*u ≤ 1/64 ∧ 2*u ≤ fieldCost a.K N a.c/8 ∧
      (36*(2*u)*(8*N)+2*u*(8*N)^2)/d₀ ≤ fieldCost a.K N a.c/8 := by
  have hc : 0 < 4*a.c := mul_pos (by norm_num) a.rate
  filter_upwards [clock_discount hc,linear_exp_discount hc 8,eventually_gt_atTop (0:ℝ)]
    with N hd hn hN
  intro u
  have hfee : Real.exp (-(4*a.c/4*N)) ≤ fieldCost a.K N a.c/8 := by
    rw [fieldCost,neg_mul,show 4*a.c/4 = a.c by ring]
    linarith only [mul_le_mul_of_nonneg_right a.size (Real.exp_pos (-(a.c*N))).le,
      Real.exp_pos (-(a.c*N))]
  exact ⟨(le_div_iff₀' (by positivity)).mpr (hn.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))),
    hd.1,hd.2.1.trans hfee,hd.2.2.trans hfee⟩

end Gauge
end Critical.Shield.Method.Vary
