import Critical.ClockWickDue

/-! Projected first and second cumulants along an observed record. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




namespace WickPrefix
open MeanPath

def truncated (e : TailRange) : TailRange :=
  ⟨e.f,min e.z 1,e.c,e.strength,lt_min e.top zero_lt_one,e.rate⟩

theorem near (h : ObservedRecord W φ q m L B J rates b.p b.j)
    (hj : j ≤ b.j) (ht : t ∈ b.p.r.arc j) :
    nearCap b.p P (rates.height φ β J * (coupling b.p.i.strength b.p.i.ε)^2)
      (coupling b.p.i.strength b.p.i.ε) j t :=
  ⟨fun i hi => h.2.2 i (by omega),fun y hy _ => h.2.2 j (by omega) y hy,
    (h.2.2 j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem upto (h : PeelControl W φ q m L B J rates e) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j, MeanUpTo b.p P j t K (truncated e) := by
  filter_upwards [h.mean K hK] with N hn
  intro b ha hv j hj t _
  have hist (i) (hi : i ≤ j) (y) (hy : y ∈ b.p.r.arc i) :
      MeanBound b.p P i y (coupling b.p.i.strength b.p.i.ε) ∧
        PeelPoints b.p P i y (truncated e).f (truncated e).z K (truncated e).c := by
    have hu := hi.trans hj
    obtain ⟨hm,hp⟩ := hn b.p ha hv.1 i (hu.trans b.inside.le) y hy (near hv hu hy)
      (fun l hl => hv.2.1 l (hl.trans_le hu))
    exact ⟨hm,fun z hz => hp z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩⟩
  exact ⟨fun i hi => hist i hi.le,fun y hy _ => hist j le_rfl y hy⟩

theorem cumulants (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j,
        (0 ≤ level b.p P j t ∧ level b.p P j t ≤ C/N) ∧
        (0 ≤ value b.p P j t ∧ value b.p P j t ≤ tiny N^249) ∧
        MeanPath.weight b.p P j t ≤ D/N*Real.exp (-(t-b.p.r.logPoint 0)) +
          D*tiny N^1017 + D/N*tiny N^249 := by
  have he : (truncated e).z ≤ 1 := min_le_right _ _
  obtain ⟨K,D,hK,hD,hp⟩ := MeanPath.covariance W φ m L J (rates.height φ β J)
    d.profiles d.moving hb he
  obtain ⟨U,_,hU,_,hu⟩ := MeanPath.smooth W φ m L B J d.profiles d.moving he
  refine ⟨capConstant (rates.height φ β J),D,(cap_pos _).le,hD,?_⟩
  unfold During at hp
  filter_upwards [hp,hu,upto (scope:=scope) h hK,upto (scope:=scope) h hU] with N hp hu h₁ h₂
  intro b ha hv j hj t ht
  subst N
  have hk := hj.trans_lt b.inside
  have hs : priorSafe b.p P j := fun i hi => hv.2.1 i (hi.trans_le hj)
  have hc := near hv hj ht
  have hl (i) (hi : i ≤ j) (y) (hy : y ∈ b.p.r.arc i) : value b.p P i y ≤ tiny b.p.i.length^249 :=
    (hu b.p rfl hv.1 i (hi.trans_lt hk) y hy (fun n hn => hs n (hn.trans_le hi))
      (h₂ b rfl hv _ (hi.trans hj) y hy)).1
  refine ⟨⟨?_,cap_bound hv.1 d.moving hk hs ht hc⟩,
    ⟨value_nonneg _ _ _ _,hl j le_rfl _ ht⟩,?_⟩
  · rw [(facts hv.1 d.moving hk hs ht).1]
    exact abs_nonneg _
  · exact hp b.p rfl hv.1 j hk t ht hc hs (h₁ b rfl hv j hj t ht) _
      (pow_nonneg (tiny_pos b.p.i.length_pos).le _) (fun i hi y hy _ => hl _ hi _ hy)

end WickPrefix
end Critical.Shield.Method
