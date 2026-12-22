import Critical.TransitBorderPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderApproachInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


theorem left (g : Gauge W φ m B A)
    (hM : M = (⌊A⌋₊:ℝ)+1)
    (hw : ∀ l ≥ A, ∃ v : Gauge W φ m B l, v.Works J R)
    (hx : Trajectory.Body.Safe β J M x)
    (ht : t ≤ -β*M) (hi : Face (g.rolling M x) t i)
    (hc : StrictPrefix (g.rolling M x) P i t (6*R)) :
    ∀ j < i, Charge W (g.rolling M x) ⌊A⌋₊ j := by
  have hn : A < M := (Nat.lt_floor_add_one A).trans_eq hM.symm
  have hm := g.pos.trans hn
  let f := approach x M
  let T := Slice β J A M x
  have he : f M = x := arrive x hm
  obtain ⟨hl,hu⟩ := Reset.neighborhood hx g.pos hn
  have hf : ContinuousOn f T := (approach_cont x M g.pos).mono
    (fun _ hl => hl.1.1)
  have hlo (l) (h : l ∈ T) : A ≤ l := h.1.1
  have hhi (l) (h : l ∈ T) : l ≤ (⌊A⌋₊:ℝ)+1 := h.1.2.trans_eq hM
  have hs (l) (h : l ∈ T) : Trajectory.Body.Safe β J l (f l) := h.2
  have hv : ∀ᶠ l in 𝓝[<] M,
      (l ∈ T ∧ l < M) ∧ StrictPrefix (g.rolling l (f l)) P i t (6*R) := by
    have hh : ∀ᶠ l in 𝓝[<] M, l ∈ T ∧ l < M :=
      (Eventually.filter_mono hu self_mem_nhdsWithin).and self_mem_nhdsWithin
    have h' : StrictPrefix (g.rolling M (f M)) P i t (6*R) := by rw [he]; exact hc
    exact hh.and ((strict_neighborhood g hf hlo hhi hs hl hi.bound h').filter_mono hu)
  obtain ⟨l,hr,hr'⟩ := exists_seq_forall_of_frequently hv.frequently
  let D := Insert.insert M (Set.range l)
  have hd : D ⊆ T := by
    rintro u (h|⟨n,rfl⟩)
    · exact h.symm ▸ hl
    exact (hr' n).1.1
  have hr₀ n : l n ∈ D := mem_insert_of_mem _ (mem_range_self n)
  have hr₁ : Tendsto l atTop (𝓝[D] M) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩
  intro j hj
  rw [← he]
  refine charge_limit g (hf.mono hd)
    (fun u h => hlo _ (hd h)) (fun u h => hhi _ (hd h)) (fun u h => hs _ (hd h))
    ((Set.countable_range l).insert M) (hj.trans_le hi.bound)
    (price_moving g hd) (mem_insert _ _) hr₁ ?_
  intro n
  have h₀ := hlo _ (hr' n).1.1
  have h₁ : ⌊l n⌋₊ = ⌊A⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono h₀)
    have hh := (Nat.floor_le (g.pos.le.trans h₀)).trans_lt
      ((hr' n).1.2.trans_eq hM)
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have h₂ : t < -β*l n := ht.trans_lt (mul_lt_mul_of_neg_left
    (hr' n).1.2 (neg_neg_of_pos q.beta))
  obtain ⟨v,hv⟩ := hw _ h₀
  exact interior g v hv (hs _ (hr' n).1.1) h₀ h₁ h₂
    ⟨hi.bound,hi.inside⟩ (hr' n).2 j hj

end Border
end Critical.Shield.Method.Vary
