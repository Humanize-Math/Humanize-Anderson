import Critical.ClockFrozenLevels
import Critical.ClockTimeCrossing

/-! The two sharp slopes on a physical strip. The anchor need not agree with the physical point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem scan_slope (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules},
      Gain W φ m B J R (rates.height φ β J) N a →
      ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
        A ≤ M → ⌊M⌋₊ = ⌊A⌋₊ → N ≤ M → M ≤ L → L ≤ 2*N →
        Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
        ∀ {z : State} (u : State),
          |g.varianceShift N (-M,x,z) u| ≤ C*‖kinetic u‖/N^2 ∧
          ∀ i j, |g.matrixShift N (-M,x,z) u i j| ≤ C*‖kinetic u‖/N := by
  obtain ⟨C,hC,hc⟩ := FrozenPrefix.slopes (scope:=fun _ => True) h hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C,hC,?_⟩
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (1024:ℝ),eventually_ge_atTop X]
    with N hlog hn hx'
  intro R a hg A M L g v x hA hf hM hL hN hx hs z u
  have hu := hL.trans hN
  have hi := hg.inward v hM hx
  obtain ⟨b,r,heq,hy,h₀,hr,_⟩ := timed_visit hb hβ hn hM hu hL
    (by linarith only [hN,hM]) le_rfl (by linarith only [hn])
    (hlog hM hu (by linarith only [hn])) hx hi hs
  have hv := time_record hx hi hs heq hy
  have hu' : -N/100 ≤ r.logRadius (r.k+1) := by linarith only [hn,hr]
  obtain ⟨i,ii,hi'⟩ := v.time_face hb hβ hM hu x
  obtain ⟨jj,hj',he⟩ := g.scan_agree (v:=v) hA hf ii hi'
  obtain ⟨j₁,j₂,_⟩ := observed_on_arc r heq hv jj hj' hu'
  have hm : b.p.i.length = M := by rw [heq,v.at_length]
  have hG : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hM]))))
  have hd : M/2 ≤ -N/100-r.logRadius 0 := by linarith only [h₀,hM,hn]
  have hh := hX M (hx'.trans hM) b hm hv r _ j₁ _ j₂ hd hG (Trajectory.Body.symm x)
    (kinetic_change x u) (kinetic_symmetric x u)
  have he' : g.scanField M x (-N/100) = r.field ((v.sample x).r.firstFace (-N/100)) (-N/100) :=
    he.trans ((congrArg (fun c => courseField c ((v.sample x).r.firstFace (-N/100))
      (-N/100)) heq.symm).trans (retained_field hv.1.origin r j₁ j₂))
  simp only [varianceShift,matrixShift,neg_neg,he']
  have hp : 0 < N := by linarith only [hn]
  exact ⟨hh.1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hp.le hM _)),fun i j => (hh.2 i j).trans
      (div_le_div_of_nonneg_left (by positivity) hp hM)⟩

end Gauge
end Critical.Shield.Method.Vary
