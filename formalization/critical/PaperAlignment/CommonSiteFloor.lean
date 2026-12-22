import Critical.ClockDiagonalRegular
import PaperAlignment.CommonAnchorKernels

/-! Interior sites have spare room in both nondegeneracy inequalities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteFloorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
theorem site_tight_cube (hn : 65536 ≤ N) (hk : 256*K ≤ N)
    (hx : Trajectory.Body.Safe β J M x) (hm : N ≤ M)
    (hs : ∀ i l, |TwoLoop.Physical.diff (v.observedMean x j t) i l| ≤ (K/N)/2) :
    matrixCube (v.observedMatrix x j t) (1/128) := by
  have hc : matrixCube (Trajectory.Body.G x) (1/256) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hm]))))
  have hk' : K/N ≤ 1/256 := (div_le_iff₀ (by linarith only [hn])).mpr
    (by linarith only [hk])
  intro i l
  exact (abs_sub_le _ (Trajectory.Body.G x i l) _).trans
    ((add_le_add ((matrix_response hs i l).trans hk') (hc i l)).trans (by norm_num))

theorem site_floor (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop,
      ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        matrixCube (g.scanMatrix (-w.1) w.2.1 (-N/100)) (1/128) ∧
        1/(4*N) ≤ g.scanVar (-w.1) w.2.1 (-N/100) := by
  obtain ⟨_,_,he⟩ := face_values h hb hβ d
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  refine ⟨X,?_⟩
  intro r hk
  filter_upwards [he,hX,eventually_ge_atTop (65536:ℝ),
    eventually_ge_atTop (256*r.K)] with N he hX hn hk'
  intro R hg n L A g w hn' ha hl hu hs
  obtain ⟨v,_,hv⟩ := hs.gauge
  have hm := ha.trans hl
  have hf : ⌊-w.1⌋₊ = ⌊A⌋₊ := (Nat.floor_eq_iff v.pos.le).mpr
    ⟨(Nat.floor_le g.pos.le).trans hl,by rwa [hn']⟩
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hm (hs.top.trans hs.short) w.2.1
  obtain ⟨hi,hi',_⟩ := g.scan_agree (v:=v) hl hf hj hj'
  obtain ⟨hm',hv',_⟩ := g.scan_first (v:=v) hl hf hj hj'
  rw [hm',hv']
  exact ⟨site_tight_cube hn hk' hv.valid hm
    (hX hk hg v hm hs.top hs.short hv.valid hv.cap _ hi hi'),
    (he hg v hm hs.top hs.short hv.valid hv.cap _ hi _ hi hi' hi').1⟩

#print axioms site_floor

end Gauge
end Critical.Shield.Method.Vary
