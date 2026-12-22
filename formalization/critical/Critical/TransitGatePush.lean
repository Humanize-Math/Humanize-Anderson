import Critical.TransitGateBack

/-! Enter a strip with the previously measured margin. At an integer
switch use the incoming comparison for the height and the mean. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGatePushInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {U : ℝ} {p : StripChain State (-U) (-K)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h

theorem enter (hn : N ≤ A) (hl : A < M) (hu : M ≤ L) (hh : M ≤ (⌊A⌋₊:ℝ)+1)
    (g : Gauge W φ m.half B A) (v : Gauge W φ m.half B M)
    (hs : Trajectory.Body.Safe (β/2) J M z)
    (hw : Through (v.sample z) P (-β*N) R) (hd : |v.meter M z (-β*N)-ζ| ≤ D') :
    Through (g.rolling M z) P (-β*N) (19/20*R) ∧
    |g.meter M z (-β*N) - v.meter M z (-β*N)| ≤ V := by
  have hm := hn.trans hl.le
  have hy := h.early_time hu
  have hr := h.improve hm hu hs v hw hd
  by_cases he : ⌊M⌋₊ = ⌊A⌋₊
  · have hf := g.to_rolling v z hl he hy hr
    obtain ⟨i,hi⟩ := h.at_meter hm hu hs v
    rw [v.agree g hi hs hl.le he,sub_self,abs_zero]
    exact ⟨spare_margin hf (by linarith only [h.radius]),h.nonneg⟩
  have he' := floor_boundary hl.le hh v.pos.le he
  have h₀ : g.grid.logPoint 0 ≤ -β*N :=
    half_start g h.short (by linarith only [hn,g.pos])
  rw [abs_sub_comm]
  exact ⟨switch_margin h.switches hn he' hs hy (by linarith only [h.radius]) hr,
    (switch_mean h.switches hn he' g v hs hy h₀
      (by linarith only [h.radius]) hw).trans (h.change M hm)⟩

theorem forward_cost (hf : GateArc W φ m B J R N L V p j) (ht' : p.time j < p.time (j+1))
    (g : Gauge W φ m.half B (-p.time (j+1)))
    (hs : ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (ht : t ∈ p.arc j)
    (hu : ∀ u ∈ Icc (p.time j) t,
      ∃ v : Gauge W φ m.half B (-u), Through (v.sample (p.piece x j u)) P (-β*N) R) :
    |g.meter (-t) (p.piece x j t) (-β*N) -
      g.meter (-p.time j) (p.node x j) (-β*N)| ≤ V*N := by
  have hsub : Icc (p.time j) t ⊆ p.arc j := Icc_subset_Icc le_rfl ht.2
  obtain ⟨C,hC,hlocal⟩ := hf.speed
  have hh (u) (ht₁ : u ∈ Icc (p.time j) t) :=
    hlocal ht' (hsub ht₁) g hs
      (hu u ht₁).choose (hu u ht₁).choose_spec
  have he := (p.transport x (F := g.view (-β*N)) (V := C) hsub
    (fun u h' => (hh u h').1) (fun u h' => (hh u (Ico_subset_Icc_self h')).2)).cost ht.1
  rw [Real.dist_eq,Function.comp_apply,Function.comp_apply,p.at_start] at he
  refine he.trans (mul_le_mul hC ?_ (sub_nonneg.mpr ht.1) h.nonneg)
  linarith only [(hf.bounds ht).1,
    (hf.bounds (left_mem_Icc.mpr (p.le _))).2,h.upper]

end GateRules
end Critical.Shield.Method.Vary
