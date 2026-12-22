import Critical.RollingViews

/-! Local velocity bounds are tested on compact sets in physical
coordinates. The estimated path is the actual solution with the
chosen initial data, with no regularity assumption at singleton slots. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x

theorem ObservesMean.on_piece (o : ObservesMean W φ m B J R N r)
    (h : Meters W φ m B p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hx : CheckAt s x J R (-β*L) i) (hj : j < p.n) (ht' : p.time j < p.time (j+1))
    (ht : t ∈ p.arc j) (hu : kept j t) :
    NearLip (F j) (p.frame x j t) ∧ LocalRay (F j) (p.frame x j t)
      (direction ((p.field j).joint (p.frame x j t))) (cost r N) := by
  obtain ⟨n,hs,_,hw,hk⟩ := hf.2.2 _ hj
  obtain ⟨g,hg⟩ := h _ hj
  obtain ⟨b,he⟩ := o.instruments n
  have hh := Site.of_kept e hb hl hx hj ht hu hs (hk _ _ ht)
  have hc := hw _ (o.covers n hh.range)
  rw [he] at hc
  have hn := slot_index hs ht'
  rw [hg]
  exact ⟨o.regular g hn (at_stop hj) _ (neg_le_neg ht.2) hh,
    (views_good.mp hc).2 g hn (at_stop hj) (neg_le_neg ht.2) hh⟩

theorem ObservesMean.follow (o : ObservesMean W φ m B J R N r)
    (h : Meters W φ m B p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hc : CrossingAt W φ m B J R N L r)
    (hb : 2*β ≤ 1) (hl : L ≤ 2*N) (hx : CheckAt s x J R (-β*L) i) :
    ∃ G, p.Along x kept G (cost r N) (cost r N) ∧
      ∀ j, ∀ t ∈ p.arc j, p.seen x G j t = p.seen x F j t := by
  have hp : 0 ≤ cost r N := mul_nonneg (by linarith only [r.size]) (Real.exp_pos _).le
  exact StripChain.extend_singletons hp
    (fun _ hj ht' _ ht hu => o.on_piece h e hf hb hl hx hj ht' ht hu)
    (fun _ hj hu _ => h.change e hf hc hb hl hj hu)

end Critical.Shield.Method.Vary
