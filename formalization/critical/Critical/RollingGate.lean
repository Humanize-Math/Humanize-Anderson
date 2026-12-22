import Critical.RollingCover
import Critical.StripContinue
import Critical.StripInward

/-! Compact tests yield the closed and relatively open steps of
continuation. At an unchanged integer index one can use the true
shortened schedule directly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

theorem margin_through {a : Course (Space Ω) m} {y R : ℝ} :
    Margin a P y R ↔ Through a P y (9/10*R) := by
  unfold Margin Through
  rw [show (9:ℝ)*R/2 = 5*(9/10*R) by ring]

theorem through_margin {y R : ℝ} (s' : Gauge W φ m B M) (x : State)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (hy : y < -β*M) :
    Margin (s.rolling M x) P y R ↔ Margin (s'.sample x) P y R := by
  rw [margin_through,margin_through,s.through s' x hl he hy]

variable {M : ℝ → ℝ} {f : ℝ → State} {y R : ℝ}
  (hM : ContinuousOn M D) (hf : ContinuousOn f D)
  (hl : ∀ t ∈ D, N ≤ M t) (hu : ∀ t ∈ D, M t ≤ (⌊N⌋₊:ℝ)+1)
  (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t))


include hM hf hl hu hs in
theorem rolling_closed (hr : 0 < R) (hd : IsClosed D) :
    IsClosed {t ∈ D | Through (s.rolling (M t) (f t)) P y R} := by
  obtain ⟨Y,_,_,F,hF,h⟩ := s.cover (y := y) hM hf hl hu hs hr
  let G (p : D × Y) := F (p.1,p.2)
  have hc : Continuous G :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have he : {t ∈ D | Through (s.rolling (M t) (f t)) P y R} =
      Subtype.val '' {t : D | ∀ z, G (t,z) ≤ 0} := by
    ext t
    constructor
    · exact fun ht => ⟨⟨t,ht.1⟩,(h t ht.1).1.mp ht.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,(h _ u.property).1.mpr hu⟩
  rw [he]
  exact hd.isClosedMap_subtype_val _ (Trajectory.closed_tests G hc)

include hM hf hl hu hs in
theorem rolling_margin (hr : 0 < R) {t : ℝ} (ht : t ∈ D)
    (he : Through (s.rolling (M t) (f t)) P y (19/20*R)) :
    ∀ᶠ u in 𝓝[D] t, Through (s.rolling (M u) (f u)) P y R := by
  obtain ⟨Y,_,_,F,hF,h⟩ := s.cover (y := y) hM hf hl hu hs hr
  let G (p : D × Y) := F (p.1,p.2)
  have hc : Continuous G :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  let t₀ : D := ⟨t,ht⟩
  have hh : ∀ᶠ u in 𝓝 t₀, ∀ z, G (u,z) < 0 :=
    (Trajectory.open_tests G hc).mem_nhds ((h t ht).2 he)
  change ∀ᶠ u in 𝓝[D] (t₀:ℝ), _
  rw [← map_nhds_subtype_val]
  exact (eventually_map.mpr (hh.mono fun u h' =>
    (h _ u.property).1.mpr (fun z => (h' z).le)))

end Gauge
end Critical.Shield.Method.Vary
