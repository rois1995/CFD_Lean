import CFDLean.Exec.FV.Contracts.EulerHO.Driver

#guard !F9Driver.selected "{"
#guard !F9Driver.selected r#"{"evidence":"empirical","boundary_condition":{"kind":"euler-physical-v1"}}"#
#guard !F9Driver.selected r#"{"evidence":"certified","measurement":{"kind":"euler1d-moving-shock-v1"}}"#
#guard !F9Driver.selected r#"{"scheme":{"reconstruction":"weno-js5"},"boundary_condition":{"kind":"copy-owner"}}"#
#guard F9Driver.selected r#"{"evidence":{}}"#
#guard F9Driver.selected r#"{"evidence":{"kind":"unknown"}}"#
#guard F9Driver.selected r#"{"scheme":{"correction":null}}"#
#guard F9Driver.selected r#"{"boundary_condition":{"kind":"euler-physical-v2"}}"#
