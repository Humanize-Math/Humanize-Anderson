import Critical.JointHighTensor

/-! Block expansion of the early screened field. The small boxes,
strip term and finite range proxy are supplied by the actual mesh.
No agreement with a prescribed limiting running clock is required. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Alarm.Mass.Force
open scoped ContinuousMap

variable {C H : ℝ}

theorem screen_sum (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hd : ∀ n, Ready P (v n) rates C H)
    (hV : Tendsto (fun n => mass P (v n)) atTop (𝓝 V))
    (f g : ℕ → Endpoint) (T : Finset ℕ) (r : T → ℚ) :
    Nonempty (Screened (fun _ => supply P)
      (fun n z => ∑ i : T, (r i : ℝ)*atOrigin P v f g n z i) (fun n => (v n).N)
      V (‖∑ i : T, (r i : ℝ) • Endpoint.target (f i) (g i)‖^2)) := by
  let k n := Classical.choice (hd n).kernel
  let ψ := Endpoint.tensor f g (fun n => Real.exp_pos (v n).x) T r
  have hp := large_period h hN
  obtain ⟨ht,A,hA,hs⟩ := Endpoint.control f g (fun n => Real.exp_pos (v n).x) T r hp
  have hw (n : ℕ) : (k n).weight ((v n).N^(-20:ℝ)*Real.exp (v n).x) ≤ H := by
    rw [show (v n).N^(-20:ℝ)*Real.exp (v n).x = Real.exp (v n).fine from
      (fineTime_eq _ _).symm]
    exact (hd n).patches.1 (k n)
  let d : WideData (supply P) (fun n => (v n).field) (fun n => (v n).N) ψ V
      (‖∑ i : T, (r i : ℝ) • Endpoint.target (f i) (g i)‖^2) :=
    ⟨fun n => radiusTime (v n).fine/16,fun n => peeling _,k,fun n => Real.exp (v n).x,
      fun n => Real.exp_pos _,A,H,⟨hA,hH⟩,hV,ht,hs.mono (fun _ hx => hx.2.2),.of_forall hw⟩
  have hm : Nonempty (WideTiles d) := by
    refine ⟨⟨φ,C,A,⟨hc,hA⟩,.of_forall (fun n => exp_le _ (h n).arc),
      hs.mono (fun _ hx => hx.2.1),hs.mono (fun _ hx => hx.1),.of_forall fun n => ?_⟩⟩
    have hh := (hd n).patches.2 (ψ n)
    rw [show Real.exp (v n).fine = (v n).N^(-20:ℝ)*Real.exp (v n).x from
      fineTime_eq _ _] at hh
    exact hh
  have he : (fun n z => ∑ i : T, (r i : ℝ)*atOrigin P v f g n z i) = d.value := by
    funext n
    exact heat_sum h hd f g T r n
  rw [he]
  exact (Classical.choice hm).screened hN
    (fun n => (h n).field_bound (hd n).length (hd n).late)

theorem heat_laplace (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (hm : MovingProbes m)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hd : ∀ n, Ready P (v n) rates C H)
    (hV : Tendsto (fun n => mass P (v n)) atTop (𝓝 V)) (f g : ℕ → Endpoint) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      (fun j => Endpoint.target (f j) (g j)) (heatFamily P v f g) := by
  have hh : V ∈ Icc 0 (budget rates) :=
    isClosed_Icc.mem_of_tendsto hV (.of_forall fun n => (hd n).compact)
  refine Laplace.transfer (X := atOrigin P v f g) ?_
    (fun n => Valid.heat_moved h hm f g n (hd n).length (hd n).late)
  exact Laplace.screened (μ := supply P) (X := atOrigin P v f g)
    (f := fun j => Endpoint.target (f j) (g j))
    hN hh.1 hh.2 (screen_sum h hN hc hH hd hV f g)

end PointCut.Look
end Critical.Shield.Method
