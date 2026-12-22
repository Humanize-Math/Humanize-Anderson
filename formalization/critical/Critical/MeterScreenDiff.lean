import Critical.MeterBoundaryValues

/-! Translate boundary values and insertion estimates to bounds
valid for any choice of observation face on the closed strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalScreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem screen_diff (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ c X : ℝ, 0 < c ∧ ∀ {a : Trajectory.Rules}, X ≤ a.K → a.c ≤ c →
      ∀ᶠ N in atTop, ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N a →
      BoundaryValues W φ m B J R N (Real.exp (-(4*a.c*N))) →
      ScreenDiff W φ m B J R N (fieldCost a.K N a.c/4) := by
  obtain ⟨c,X,hc,hf⟩ := face_agreement h hb hβ d
  obtain ⟨_,_,he⟩ := face_values h hb hβ d
  obtain ⟨Y,hY⟩ := shift_order h hb hβ d
  refine ⟨c,max X Y,hc,?_⟩
  intro a hk ha
  filter_upwards [hf (le_of_max_le_left hk) ha,he,hY,boundary_discount a,
    eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (64*a.K)] with N hf hp hs hd hn hk'
  intro R hg hq A M L g v x hA hl hL hu ht hx hc j hj hj'
  have hn' : 0 < N := by linarith only [hn]
  have hM := hA.trans hl
  obtain ⟨hi,hi',_⟩ := scan_agree (v:=v) v le_rfl rfl hj hj'
  obtain ⟨hm,hv,hy⟩ := scan_first (v:=v) v le_rfl rfl hj hj'
  obtain ⟨h₁,h₂⟩ := hf hg v hM hL hu hx hc _ hi j hj hi' hj'
  rw [← hm] at h₂
  rw [← hy] at h₁
  have hb' := (hp hg v hM hL hu hx hc _ hi _ hi hi' hi').1
  rw [← hv] at hb'
  have hG := effective_cube hn hk' hx hM (hs (le_of_max_le_right hk) hg v hM hL hu hx hc _ hi hi')
  rw [← hm] at hG
  obtain ⟨h₃,h₄⟩ := hq.readings (Real.exp_pos _).le g v hA hl hL hu ht hx hc hj hj'
  have hb₀ : 1/(8*N) ≤ 1/(4*N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hn])
  have he := clock_lipschitz hG hd.2.1 h₄ (by positivity : 0 < 8*N)
    (lower_after_change hn' hb' hd.1 h₃) (hb₀.trans hb') h₃
  have h₅ : |g.scanClock M x (-N/100)-v.scanClock M x (-N/100)| ≤ fieldCost a.K N a.c/8 :=
    he.trans hd.2.2.2
  have aux {x y z : ℝ} (h : |x-y| ≤ fieldCost a.K N a.c/8)
      (h' : |z-y| ≤ fieldCost a.K N a.c/8) : |x-z| ≤ fieldCost a.K N a.c/4 := by
    rw [abs_sub_comm] at h'
    exact (abs_sub_le x y z).trans (by linarith only [h,h'])
  exact ⟨aux h₁ h₅,fun k l => aux (h₂ k l) ((h₄ k l).trans hd.2.2.1)⟩

end Gauge
end Critical.Shield.Method.Vary
