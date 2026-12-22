import R2DFormalGen.Compatibility
open R2DFormalGen
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace R2DFormalGen.Certificates
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|bouligand_crack_twisting:LayerControls>bouligand_crack_twisting:SpatialTwist|magnetic_microswimmer:state_input
def cert100 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified100 : rejected cert100 13 = true := by decide
theorem excluded100 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert100, admits st.rule s) := exclusion_sound _ _ verified100
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|bouligand_crack_twisting:LayerControls>bouligand_crack_twisting:SpatialTwist|spider_double_peeling:InitialAngleControl
def cert101 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified101 : rejected cert101 13 = true := by decide
theorem excluded101 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert101, admits st.rule s) := exclusion_sound _ _ verified101
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|bouligand_crack_twisting:LayerControls>bouligand_crack_twisting:SurfaceNormal|healing_fiber_bundle:DamageExponentPort
def cert102 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified102 : rejected cert102 13 = true := by decide
theorem excluded102 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert102, admits st.rule s) := exclusion_sound _ _ verified102
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:CriticalReadouts|magnetic_microswimmer:state_input
def cert103 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified103 : rejected cert103 13 = true := by decide
theorem excluded103 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert103, admits st.rule s) := exclusion_sound _ _ verified103
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|bone_damping:EndGapTransfer
def cert104 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified104 : rejected cert104 13 = true := by decide
theorem excluded104 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert104, admits st.rule s) := exclusion_sound _ _ verified104
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|hierarchical_tape_adhesion:BaseControls
def cert105 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified105 : rejected cert105 13 = true := by decide
theorem excluded105 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert105, admits st.rule s) := exclusion_sound _ _ verified105
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|lce_rotor:ThermalGeometryInput
def cert106 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified106 : rejected cert106 13 = true := by decide
theorem excluded106 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert106, admits st.rule s) := exclusion_sound _ _ verified106
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|salvinia_wetting:IntrinsicYoungProduct
def cert107 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified107 : rejected cert107 13 = true := by decide
theorem excluded107 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert107, admits st.rule s) := exclusion_sound _ _ verified107
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|salvinia_wetting:MicroWenzelProduct
def cert108 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified108 : rejected cert108 13 = true := by decide
theorem excluded108 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert108, admits st.rule s) := exclusion_sound _ _ verified108
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|thermal_cell:RawCellInputs
def cert109 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified109 : rejected cert109 13 = true := by decide
theorem excluded109 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert109, admits st.rule s) := exclusion_sound _ _ verified109
-- electric_balloon:geometry_ports|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl>spider_double_peeling:PreparedSymmetricPair|turtle_bending:PureBendingSectionProduct
def cert110 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 2, 4], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [4, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 12], rows := [[0, 2], [1, 1], [2, 0]] }, target := 12 },
  { rule := { vars := [12, 10, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [5, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [13, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 13 },
  { rule := { vars := [13, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 13 }
]
theorem verified110 : rejected cert110 13 = true := by decide
theorem excluded110 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert110, admits st.rule s) := exclusion_sound _ _ verified110
-- electric_balloon:geometry_ports|hierarchical_tape_adhesion:BaseControls>hierarchical_tape_adhesion:HierarchyGeometry|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:AssembledTipLocalPose|bouligand_crack_twisting:LayerControls
def cert111 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [4, 1, 9], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 9 },
  { rule := { vars := [9, 5, 10], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [10, 3, 11], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [11, 7, 12], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [12, 2, 13], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [13, 6, 14], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 14 },
  { rule := { vars := [14, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [17, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [17, 16], rows := [[0, 0], [1, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [18, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [18, 17], rows := [[0, 0], [1, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [19, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [19, 18], rows := [[0, 0], [1, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [21, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 21 },
  { rule := { vars := [19, 23], rows := [[0, 2], [1, 1], [2, 0]] }, target := 23 },
  { rule := { vars := [23, 20, 22], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 22 },
  { rule := { vars := [21, 22], rows := [[0, 0], [1, 1], [2, 2]] }, target := 21 },
  { rule := { vars := [24, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 24 },
  { rule := { vars := [24, 21], rows := [[0, 0], [1, 1], [2, 2]] }, target := 24 },
  { rule := { vars := [15, 24], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [25, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 25 },
  { rule := { vars := [25, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 25 }
]
theorem verified111 : rejected cert111 25 = true := by decide
theorem excluded111 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert111, admits st.rule s) := exclusion_sound _ _ verified111
-- electric_balloon:geometry_ports|hierarchical_tape_adhesion:BaseControls>hierarchical_tape_adhesion:HierarchyGeometry|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:AssembledTipLocalPose|spider_double_peeling:InitialAngleControl
def cert112 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [4, 1, 9], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 9 },
  { rule := { vars := [9, 5, 10], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [10, 3, 11], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [11, 7, 12], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [12, 2, 13], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [13, 6, 14], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 14 },
  { rule := { vars := [14, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [17, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [17, 16], rows := [[0, 0], [1, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [18, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [18, 17], rows := [[0, 0], [1, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [19, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [19, 18], rows := [[0, 0], [1, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [21, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 21 },
  { rule := { vars := [19, 23], rows := [[0, 2], [1, 1], [2, 0]] }, target := 23 },
  { rule := { vars := [23, 20, 22], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 22 },
  { rule := { vars := [21, 22], rows := [[0, 0], [1, 1], [2, 2]] }, target := 21 },
  { rule := { vars := [24, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 24 },
  { rule := { vars := [24, 21], rows := [[0, 0], [1, 1], [2, 2]] }, target := 24 },
  { rule := { vars := [15, 24], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [25, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 25 },
  { rule := { vars := [25, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 25 }
]
theorem verified112 : rejected cert112 25 = true := by decide
theorem excluded112 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert112, admits st.rule s) := exclusion_sound _ _ verified112
-- electric_balloon:geometry_ports|hierarchical_tape_adhesion:BaseControls>hierarchical_tape_adhesion:HierarchyGeometry|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|bouligand_crack_twisting:LayerControls
def cert113 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [4, 1, 9], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 9 },
  { rule := { vars := [9, 5, 10], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [10, 3, 11], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [11, 7, 12], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [12, 2, 13], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [13, 6, 14], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 14 },
  { rule := { vars := [14, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [17, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [17, 16], rows := [[0, 0], [1, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [18, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [18, 17], rows := [[0, 0], [1, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [19, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [19, 18], rows := [[0, 0], [1, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [19, 22], rows := [[0, 2], [1, 1], [2, 0]] }, target := 22 },
  { rule := { vars := [22, 20, 21], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 21 },
  { rule := { vars := [15, 21], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [23, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 23 },
  { rule := { vars := [23, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 23 }
]
theorem verified113 : rejected cert113 23 = true := by decide
theorem excluded113 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert113, admits st.rule s) := exclusion_sound _ _ verified113
-- electric_balloon:geometry_ports|hierarchical_tape_adhesion:BaseControls>hierarchical_tape_adhesion:HierarchyGeometry|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl
def cert114 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [4, 1, 9], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 9 },
  { rule := { vars := [9, 5, 10], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [10, 3, 11], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [11, 7, 12], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [12, 2, 13], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [13, 6, 14], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 14 },
  { rule := { vars := [14, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [17, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [17, 16], rows := [[0, 0], [1, 1], [2, 2]] }, target := 17 },
  { rule := { vars := [18, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [18, 17], rows := [[0, 0], [1, 1], [2, 2]] }, target := 18 },
  { rule := { vars := [19, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [20, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 20 },
  { rule := { vars := [19, 18], rows := [[0, 0], [1, 1], [2, 2]] }, target := 19 },
  { rule := { vars := [19, 22], rows := [[0, 2], [1, 1], [2, 0]] }, target := 22 },
  { rule := { vars := [22, 20, 21], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 21 },
  { rule := { vars := [15, 21], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [23, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 23 },
  { rule := { vars := [23, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 23 }
]
theorem verified114 : rejected cert114 23 = true := by decide
theorem excluded114 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert114, admits st.rule s) := exclusion_sound _ _ verified114
-- electric_balloon:geometry_ports|turtle_bending:PureBendingSectionProduct>turtle_bending:WholeSectionNormalizationProduct|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:AssembledTipLocalPose|bouligand_crack_twisting:LayerControls
def cert115 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1], rows := [[2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 1, 4], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [3, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [10, 9], rows := [[0, 0], [1, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [12, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 12 },
  { rule := { vars := [10, 14], rows := [[0, 2], [1, 1], [2, 0]] }, target := 14 },
  { rule := { vars := [14, 11, 13], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [12, 13], rows := [[0, 0], [1, 1], [2, 2]] }, target := 12 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [15, 12], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [6, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 }
]
theorem verified115 : rejected cert115 16 = true := by decide
theorem excluded115 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert115, admits st.rule s) := exclusion_sound _ _ verified115
-- electric_balloon:geometry_ports|turtle_bending:PureBendingSectionProduct>turtle_bending:WholeSectionNormalizationProduct|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:AssembledTipLocalPose|spider_double_peeling:InitialAngleControl
def cert116 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1], rows := [[2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 1, 4], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [3, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [10, 9], rows := [[0, 0], [1, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [12, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 12 },
  { rule := { vars := [10, 14], rows := [[0, 2], [1, 1], [2, 0]] }, target := 14 },
  { rule := { vars := [14, 11, 13], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 13 },
  { rule := { vars := [12, 13], rows := [[0, 0], [1, 1], [2, 2]] }, target := 12 },
  { rule := { vars := [15, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 15 },
  { rule := { vars := [15, 12], rows := [[0, 0], [1, 1], [2, 2]] }, target := 15 },
  { rule := { vars := [6, 15], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [16, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 16 },
  { rule := { vars := [16, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 16 }
]
theorem verified116 : rejected cert116 16 = true := by decide
theorem excluded116 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert116, admits st.rule s) := exclusion_sound _ _ verified116
-- electric_balloon:geometry_ports|turtle_bending:PureBendingSectionProduct>turtle_bending:WholeSectionNormalizationProduct|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|bouligand_crack_twisting:LayerControls
def cert117 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1], rows := [[2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 1, 4], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [3, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [10, 9], rows := [[0, 0], [1, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 13], rows := [[0, 2], [1, 1], [2, 0]] }, target := 13 },
  { rule := { vars := [13, 11, 12], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [6, 12], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [14, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 14 },
  { rule := { vars := [14, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 14 }
]
theorem verified117 : rejected cert117 14 = true := by decide
theorem excluded117 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert117, admits st.rule s) := exclusion_sound _ _ verified117
-- electric_balloon:geometry_ports|turtle_bending:PureBendingSectionProduct>turtle_bending:WholeSectionNormalizationProduct|fluidic_paper_actuator:StaticWetFront>fluidic_paper_actuator:WetArcLocalPose|spider_double_peeling:InitialAngleControl
def cert118 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1], rows := [[2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 1, 4], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 4 },
  { rule := { vars := [3, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [10, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [10, 9], rows := [[0, 0], [1, 1], [2, 2]] }, target := 10 },
  { rule := { vars := [10, 13], rows := [[0, 2], [1, 1], [2, 0]] }, target := 13 },
  { rule := { vars := [13, 11, 12], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 12 },
  { rule := { vars := [6, 12], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [14, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 14 },
  { rule := { vars := [14, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 14 }
]
theorem verified118 : rejected cert118 14 = true := by decide
theorem excluded118 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert118, admits st.rule s) := exclusion_sound _ _ verified118
-- electrothermal_mirror:Normalization|pnipam_bilayer:ConditionedNominalBilayer>pnipam_bilayer:EffectiveBilayerCurvature|healing_fiber_bundle:TensileControls>healing_fiber_bundle:DamageExponentPort|terfenol_magnetostriction:BranchFactorPorts
def cert119 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 1], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [3, 2, 6], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 6 },
  { rule := { vars := [6, 5], rows := [[0, 2], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [4, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 }
]
theorem verified119 : rejected cert119 7 = true := by decide
theorem excluded119 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert119, admits st.rule s) := exclusion_sound _ _ verified119
-- electrothermal_mirror:Normalization|pnipam_bilayer:ConditionedNominalBilayer>pnipam_bilayer:LongitudinalFreeStrainPair|healing_fiber_bundle:TensileControls>healing_fiber_bundle:DamageExponentPort|terfenol_magnetostriction:BranchFactorPorts
def cert120 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 1, 5], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 5 },
  { rule := { vars := [5, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [4, 3, 8], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 2], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [6, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 }
]
theorem verified120 : rejected cert120 9 = true := by decide
theorem excluded120 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert120, admits st.rule s) := exclusion_sound _ _ verified120
-- fluidic_paper_actuator:EquilibratedWetSection|thermal_cell:VerticalStrainPort>thermal_cell:RequestedRVEReadouts|healing_fiber_bundle:CommonDisplacementProduct>healing_fiber_bundle:FibreConstitutiveProduct|terfenol_magnetostriction:ConstitutiveResponsePorts
def cert121 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 1], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [3, 2, 5], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 5 },
  { rule := { vars := [4, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [6, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 }
]
theorem verified121 : rejected cert121 6 = true := by decide
theorem excluded121 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert121, admits st.rule s) := exclusion_sound _ _ verified121
-- fluidic_paper_actuator:EquilibratedWetSection|thermal_cell:VerticalStrainPort>thermal_cell:RequestedRVEReadouts|healing_fiber_bundle:ExpectedPopulationProduct>healing_fiber_bundle:FibreConstitutiveProduct|terfenol_magnetostriction:ConstitutiveResponsePorts
def cert122 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 1], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [2, 3, 6], rows := [[0, 0, 2], [0, 1, 1], [0, 2, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [2, 0, 0], [2, 1, 1], [2, 2, 2]] }, target := 6 },
  { rule := { vars := [5, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 2, 7], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 7 },
  { rule := { vars := [4, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [8, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 }
]
theorem verified122 : rejected cert122 8 = true := by decide
theorem excluded122 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert122, admits st.rule s) := exclusion_sound _ _ verified122
-- fluidic_paper_actuator:EquilibratedWetSection|thermal_cell:VerticalStrainPort>thermal_cell:RequestedRVEReadouts|healing_fiber_bundle:TensileControls>healing_fiber_bundle:FibreConstitutiveProduct|terfenol_magnetostriction:ConstitutiveResponsePorts
def cert123 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [1, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 1], rows := [[0, 0], [1, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [5, 3], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [6, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [6, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 6 },
  { rule := { vars := [7, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 6], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [8, 7], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [9, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [2, 8, 10], rows := [[0, 0, 2], [0, 1, 1], [0, 2, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [2, 0, 0], [2, 1, 1], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [9, 10], rows := [[0, 0], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [9, 2, 11], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 11 },
  { rule := { vars := [4, 11], rows := [[0, 0], [1, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [12, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 12 },
  { rule := { vars := [12, 4], rows := [[0, 0], [1, 1], [2, 2]] }, target := 12 }
]
theorem verified123 : rejected cert123 12 = true := by decide
theorem excluded123 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert123, admits st.rule s) := exclusion_sound _ _ verified123
-- fluidic_paper_actuator:PreparedMaterialsAndPartition|healing_fiber_bundle:TensileControls>healing_fiber_bundle:DamageExponentPort|terfenol_magnetostriction:BranchFactorPorts>terfenol_magnetostriction:TensorReadouts|pnipam_bilayer:LongitudinalFreeStrainPair
def cert124 : List Step := [
  { rule := { vars := [0], rows := [[1]] }, target := 0 },
  { rule := { vars := [1, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 1 },
  { rule := { vars := [2, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 2 },
  { rule := { vars := [2, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 2 },
  { rule := { vars := [3, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 3 },
  { rule := { vars := [3, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]] }, target := 3 },
  { rule := { vars := [1, 0], rows := [[0, 0], [0, 1], [0, 2], [1, 2], [2, 2]] }, target := 1 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [5, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [4, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 4 },
  { rule := { vars := [1, 2, 6], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 6 },
  { rule := { vars := [6, 3, 7], rows := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 0], [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 2], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 7 },
  { rule := { vars := [7, 5], rows := [[0, 0], [1, 1], [2, 2]] }, target := 5 },
  { rule := { vars := [8, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [5, 4, 10], rows := [[0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 0, 0], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 2]] }, target := 10 },
  { rule := { vars := [10, 9], rows := [[0, 2], [1, 1], [2, 2]] }, target := 9 },
  { rule := { vars := [8, 9], rows := [[0, 0], [1, 1], [2, 2]] }, target := 8 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 0], rows := [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2]] }, target := 11 },
  { rule := { vars := [11, 8], rows := [[0, 0], [1, 1], [2, 2]] }, target := 11 }
]
theorem verified124 : rejected cert124 11 = true := by decide
theorem excluded124 : ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧ (∀ st ∈ cert124, admits st.rule s) := exclusion_sound _ _ verified124
#print axioms excluded100
end R2DFormalGen.Certificates
